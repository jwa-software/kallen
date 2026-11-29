(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Data.Calendar.Gregorian.Date.
From JW Require Import Data.Calendar.Month.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Number.Binary.SignedBin.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From KAllen Require Import Chronon.
From KAllen Require Import Time.
From KAllen Require Import CivilTime.
From KAllen Require Import Precision.
From KAllen Require Import Instant.
From KAllen Require Import PartialDateTime.

(* The comparison of two date-times as the CQL specification states it, by
 * precision. It is not the comparison of this development, which is that of
 * the instants of the two values; it is here so that the two can be told
 * apart where their results differ.
 *
 * CQL goes through the fields from the year down. Two fields that are both
 * written and differ decide; two that are the same lead to the next field;
 * a field that only one of the two values writes ends the comparison with
 * no result; a field that neither writes, or the end of the fields, ends it
 * as a tie. The second and its fraction are one field, and a fraction that
 * is not written counts as zero.
 *
 * The fields are compared as they are written, so the rule is stated for
 * two values of one offset. For different offsets CQL first moves both to
 * the offset of the request that is being evaluated, which is not a part of
 * either value.
 *)
Module Cql. (* Cql *)

(* One step, for the field of [unit]: [c] compares the two fields, and [rest]
 * is the result of the finer fields.
 *)
(* [Precision -> Precision -> Precision -> Comparison -> Option Comparison
 *  -> Option Comparison]
 *)
Definition compare_field :=
  fun (unit : Precision) (p1 : Precision) (p2 : Precision)
      (c : Comparison) (rest : Option Comparison) .
    PartialDateTime.select unit p1
      (PartialDateTime.select unit p2
        (match c with
         | Comparison.Eq => rest
         | _             => Some c
         end)
        None)
      (PartialDateTime.select unit p2 None (Some Comparison.Eq)).

(* [Some Comparison.Lt] or [Some Comparison.Gt] when a field decides,
 * [Some Comparison.Eq] for a tie, and [None] when a field is written in only
 * one of the two values. The fields are those of [PartialDateTime.first],
 * where every field that is not written is at its least, so that a fraction
 * of the second that is not written is zero.
 *)
(* [PartialDateTime -> PartialDateTime -> Option Comparison] *)
Definition compare := fun (x : PartialDateTime) (y : PartialDateTime) .
  compare_field Precision.Year (PartialDateTime.precision x) (PartialDateTime.precision y)
    (Bin.compare
      (Date.year (CivilTime.date (PartialDateTime.first x)))
      (Date.year (CivilTime.date (PartialDateTime.first y))))
    (compare_field
      Precision.Month (PartialDateTime.precision x) (PartialDateTime.precision y)
      (Month.compare
        (Date.month (CivilTime.date (PartialDateTime.first x)))
        (Date.month (CivilTime.date (PartialDateTime.first y))))
      (compare_field
        Precision.Day (PartialDateTime.precision x) (PartialDateTime.precision y)
        (Bin.compare
          (Date.day (CivilTime.date (PartialDateTime.first x)))
          (Date.day (CivilTime.date (PartialDateTime.first y))))
        (compare_field
          Precision.Hour (PartialDateTime.precision x) (PartialDateTime.precision y)
          (Bin0.compare
            (Time.hour (CivilTime.time (PartialDateTime.first x)))
            (Time.hour (CivilTime.time (PartialDateTime.first y))))
          (compare_field
            Precision.Minute (PartialDateTime.precision x) (PartialDateTime.precision y)
            (Bin0.compare
              (Time.minute (CivilTime.time (PartialDateTime.first x)))
              (Time.minute (CivilTime.time (PartialDateTime.first y))))
            (compare_field
              Precision.Second (PartialDateTime.precision x) (PartialDateTime.precision y)
              (Bin0.compare
                (Time.microseconds_in_second
                 * Time.second (CivilTime.time (PartialDateTime.first x))
                 + Time.microsecond (CivilTime.time (PartialDateTime.first x)))%b0
                (Time.microseconds_in_second
                 * Time.second (CivilTime.time (PartialDateTime.first y))
                 + Time.microsecond (CivilTime.time (PartialDateTime.first y)))%b0)
              (Some Comparison.Eq)))))).

(* [=] of CQL: a tie is [Kleene3.true]. *)
(* [PartialDateTime -> PartialDateTime -> Kleene3] *)
Definition equal := fun (x : PartialDateTime) (y : PartialDateTime) .
  match compare x y with
  | Some Comparison.Eq => Kleene3.true
  | Some _             => Kleene3.false
  | None               => Kleene3.unknown
  end.

(* [<] of CQL: a tie is [Kleene3.false]. [>] is [less] with the two values
 * exchanged.
 *)
(* [PartialDateTime -> PartialDateTime -> Kleene3] *)
Definition less := fun (x : PartialDateTime) (y : PartialDateTime) .
  match compare x y with
  | Some Comparison.Lt => Kleene3.true
  | Some _             => Kleene3.false
  | None               => Kleene3.unknown
  end.

(* [<=] of CQL: a tie is [Kleene3.true]. [>=] is [less_or_equal] with the two
 * values exchanged.
 *)
(* [PartialDateTime -> PartialDateTime -> Kleene3] *)
Definition less_or_equal := fun (x : PartialDateTime) (y : PartialDateTime) .
  match compare x y with
  | Some Comparison.Gt => Kleene3.false
  | Some _             => Kleene3.true
  | None               => Kleene3.unknown
  end.

Module equal. (* equal *)

Module monotonicity. (* equal.monotonicity *)

(* [Kleene3.true] of [equal] does not survive refinement, as it does for every
 * operator of [Operator]. Take the 3rd and the 20th of May 2026. Read only
 * down to the month, both are May 2026, and [equal] returns [Kleene3.true]:
 * a tie at the month, where both values stop. Each day narrows its month, by
 * [PartialDateTime.truncation.refinement], and of the two days [equal]
 * returns [Kleene3.false].
 *)
(* equal.monotonicity.counterexample *)
Theorem counterexample
  : forsome (x : PartialDateTime) . forsome (y : PartialDateTime) .
      (PartialDateTime.instant (PartialDateTime.truncate Precision.Month x)
       [= PartialDateTime.instant x)%instant
      /\ (PartialDateTime.instant (PartialDateTime.truncate Precision.Month y)
          [= PartialDateTime.instant y)%instant
      /\ equal
           (PartialDateTime.truncate Precision.Month x)
           (PartialDateTime.truncate Precision.Month y)
         = Kleene3.true
      /\ equal x y = Kleene3.false.
Proof.
  exists
    (PartialDateTime.introduction
      Precision.Day
      (CivilTime.introduction
        (Date.introduction 2026%b_decimal Month.May 3%b_decimal I)
        Time.Min
        SignedBin.Zero
        I)).
  exists
    (PartialDateTime.introduction
      Precision.Day
      (CivilTime.introduction
        (Date.introduction 2026%b_decimal Month.May 20%b_decimal I)
        Time.Min
        SignedBin.Zero
        I)).
  divide et impera.
  - ipso (PartialDateTime.truncation.refinement Precision.Month _).
  - divide et impera.
    + ipso (PartialDateTime.truncation.refinement Precision.Month _).
    + divide et impera.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
Qed.

End monotonicity. (* equal.monotonicity *)

End equal. (* equal *)

End Cql. (* Cql *)
