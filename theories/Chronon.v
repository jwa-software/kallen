(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Machine.Int64.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Declare Scope kallen_chronon_scope.
Delimit Scope kallen_chronon_scope with chronon.

(* A chronon is one microsecond of the time line, numbered by an integer.
 * Chronon 0 is the origin, 2000-01-01 00:00:00, the origin of a PostgreSQL
 * timestamp. A value of this type is a finite chronon, or negative or
 * positive infinity.
 *)
Module Chronon. (* Chronon *)

Local Open Scope jw_int64_scope.

(* The earliest finite chronon: 10^18 microseconds, about 31,700 years, before
 * the origin.
 *)
(* [Int64] *)
Definition min_value : Int64 := (-1000000000000000000).

(* The latest finite chronon. It is far below the limit of an [Int64], so a
 * step from a finite chronon never wraps.
 *)
(* [Int64] *)
Definition max_value : Int64 := 1000000000000000000.

(* Negative infinity: earlier than every finite chronon. It lies below
 * [min_value].
 *)
(* [Int64] *)
Definition negative_infinity_value : Int64 := (-4000000000000000000).

(* Positive infinity: later than every finite chronon. It lies above
 * [max_value].
 *)
(* [Int64] *)
Definition positive_infinity_value : Int64 := 4000000000000000000.

(* A finite chronon. *)
(* [Int64 -> Bool] *)
Definition is_finite_value := fun (v : Int64) .
  (Comparable.le Int64.compare min_value v && Comparable.le Int64.compare v max_value)%bool.

(* [Int64 -> Bool] *)
Definition is_negative_infinity_value := fun (v : Int64) .
  Comparable.eq Int64.compare v negative_infinity_value.

(* [Int64 -> Bool] *)
Definition is_positive_infinity_value := fun (v : Int64) .
  Comparable.eq Int64.compare v positive_infinity_value.

(* A finite chronon, or one of the two infinities. *)
(* [Int64 -> Bool] *)
Definition is_valid := fun (v : Int64) .
  ((is_finite_value v || is_negative_infinity_value v) || is_positive_infinity_value v)%bool.

(* The number, with the proof that it is valid, so no other [Int64] can
 * be built into a chronon.
 *)
Inductive T : Type :=
  | introduction
    : forall (v : Int64) . Assert (is_valid v) -> T.

Abbreviation Chronon := T.

(* [Chronon -> Int64] *)
Definition value := fun (c : Chronon) .
  match c with
  | Chronon.introduction v _ => v
  end.

(* The chronon of [v], [None] when [v] is not valid. *)
(* [Int64 -> Option Chronon] *)
Definition make := fun (v : Int64) .
  Assert.guard (is_valid v) (Chronon.introduction v).

(* The earliest and the latest finite chronon. *)
(* [Chronon] *)
Definition Min : Chronon := Chronon.introduction min_value I.

(* [Chronon] *)
Definition Max : Chronon := Chronon.introduction max_value I.

(* The two infinities. *)
(* [Chronon] *)
Definition NegativeInfinity : Chronon := Chronon.introduction negative_infinity_value I.

(* [Chronon] *)
Definition PositiveInfinity : Chronon := Chronon.introduction positive_infinity_value I.

(* The order of time is the order of the numbers. *)
(* [Chronon -> Chronon -> Comparison] *)
Definition compare := fun (c1 : Chronon) (c2 : Chronon) .
  Int64.compare (value c1) (value c2).

(* [Chronon -> Chronon -> Prop] *)
Definition LessThan := fun (c1 : Chronon) (c2 : Chronon) . value c1 < value c2.

Notation "c1 < c2" := (LessThan c1 c2) (only parsing)
  : kallen_chronon_scope.

(* [Chronon -> Chronon -> Prop] *)
Definition LessOrEqual := fun (c1 : Chronon) (c2 : Chronon) . c1 = c2 \/ LessThan c1 c2.

Notation "c1 <= c2" := (LessOrEqual c1 c2) (only parsing)
  : kallen_chronon_scope.

Notation "c1 > c2" := (LessThan c2 c1) (only parsing)
  : kallen_chronon_scope.
Notation "c1 >= c2" := (LessOrEqual c2 c1) (only parsing)
  : kallen_chronon_scope.

(* A finite chronon, as opposed to an infinity. *)
(* [Chronon -> Bool] *)
Definition is_finite := fun (c : Chronon) .
  (Comparable.le compare Min c && Comparable.le compare c Max)%bool.

(* Two proofs of one validity are equal, so a chronon is its value. *)
(* extensionality *)
Theorem extensionality
  : forall (c1 : Chronon) (c2 : Chronon) . value c1 = value c2 -> c1 = c2.
Proof.
  intros c1 c2.
  match &c1 with | introduction v1 a1 end.
  match &c2 with | introduction v2 a2 end.
  simpl value in |- *.
  intro e.
  extro &a2.
  match &e with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {c1 : Chronon} {c2 : Chronon} {c3 : Chronon} .
      (c1 < c2)%chronon -> (c2 < c3)%chronon -> (c1 < c3)%chronon.
Proof.
  intros c1 c2 c3 h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (Int64.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (c1 : Chronon) (c2 : Chronon) .
      (compare c1 c2 = Comparison.Lt <-> (c1 < c2)%chronon)
      /\ (compare c1 c2 = Comparison.Eq <-> c1 = c2).
Proof.
  intros c1 c2.
  simpl compare, LessThan in |- *.
  match (Int64.comparison.specification (value &c1) (value &c2)) with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (extensionality &c1 &c2 (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru value, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (c1 : Chronon) (c2 : Chronon) .
      compare c1 c2 = Comparison.transpose (compare c2 c1).
Proof.
  intros c1 c2.
  simpl compare in |- *.
  ipso (Int64.comparison.antisymmetry (value &c1) (value &c2)).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare LessThan :=
  {| Comparable.transitivity := @order.strict.transitivity
  ; Comparable.specification := comparison.specification
  ; Comparable.antisymmetry := comparison.antisymmetry |}.

Module bound. (* bound *)

(* bound.range *)
Theorem range
  : forall (c : Chronon) .
      is_finite c = true -> (Min <= c)%chronon /\ (c <= Max)%chronon.
Proof.
  intros c h.
  let proof a := modus aequans (Assert.specification _), &h.
  simpl is_finite in &a.
  match (modus aequans (Assert.conjunction _ _), &a) with | lower upper end.
  let proof l := modus aequans (Assert.specification _), &lower.
  let proof u := modus aequans (Assert.specification _), &upper.
  divide et impera.
  - ipso (modus aequans (Comparable.order.reflection Min &c), &l).
  - ipso (modus aequans (Comparable.order.reflection &c Max), &u).
Qed.

End bound. (* bound *)

Module infinity. (* infinity *)

Module negative. (* infinity.negative *)

(* infinity.negative.minimum *)
Theorem minimum : forall (c : Chronon) . (NegativeInfinity <= c)%chronon.
Proof.
  intro c.
  match &c with | introduction v a end.
  let proof cases := modus aequans (Assert.disjunction _ _), &a.
  match &cases with | rest | above end.
  - match (modus aequans (Assert.disjunction _ _), &rest) with
    | finite
    | below
    end.
    + match (modus aequans (Assert.conjunction _ _), &finite) with | lower _ end.
      let proof bounded :=
        modus aequans
          (Comparable.order.reflection min_value &v),
          (modus aequans (Assert.specification _), &lower).
      lemma computed : Int64.compare negative_infinity_value min_value = Comparison.Lt.
      {
        ipso (Identity.reflexivity _).
      }
      let proof under :=
        modus aequans
          (Comparable.comparison.strict.specification negative_infinity_value min_value),
          &computed.
      ipso (disjoin _, (Comparable.order.mixed.right.transitivity &under &bounded)).
    + let proof e :=
        modus aequans
          (Comparable.comparison.equality.reflection
            &v
            negative_infinity_value),
          (modus aequans (Assert.specification _), &below).
      ipso (disjoin (extensionality NegativeInfinity (Chronon.introduction &v &a) (symm &e)), _).
  - let proof e :=
      modus aequans
        (Comparable.comparison.equality.reflection &v positive_infinity_value),
        (modus aequans (Assert.specification _), &above).
    lemma under : negative_infinity_value < v.
    {
      leibniz &e in |- *.
      lemma computed : Int64.compare negative_infinity_value positive_infinity_value = Comparison.Lt.
      {
        ipso (Identity.reflexivity _).
      }
      ipso
        (modus aequans
          (Comparable.comparison.strict.specification
            negative_infinity_value
            positive_infinity_value),
          &computed).
    }
    ipso (disjoin _, &under).
Qed.

End negative. (* infinity.negative *)

Module positive. (* infinity.positive *)

(* infinity.positive.maximum *)
Theorem maximum : forall (c : Chronon) . (c <= PositiveInfinity)%chronon.
Proof.
  intro c.
  match &c with | introduction v a end.
  let proof cases := modus aequans (Assert.disjunction _ _), &a.
  match &cases with  | rest | above end.
  - match (modus aequans (Assert.disjunction _ _), &rest) with | finite | below end.
    + match (modus aequans (Assert.conjunction _ _), &finite) with | _ upper end.
      let proof bounded :=
        modus aequans
          (Comparable.order.reflection &v max_value),
          (modus aequans (Assert.specification _), &upper).
      lemma computed
        : Int64.compare max_value positive_infinity_value = Comparison.Lt.
      {
        ipso (Identity.reflexivity _).
      }
      let proof over :=
        modus aequans
          (Comparable.comparison.strict.specification max_value positive_infinity_value),
          &computed.
      ipso (disjoin _, (Comparable.order.mixed.left.transitivity &bounded &over)).
    + let proof e :=
        modus aequans
          (Comparable.comparison.equality.reflection &v negative_infinity_value),
          (modus aequans (Assert.specification _), &below).
      lemma over : v < positive_infinity_value.
      {
        leibniz &e in |- *.
        lemma computed
          : Int64.compare negative_infinity_value positive_infinity_value = Comparison.Lt.
        {
          ipso (Identity.reflexivity _).
        }
        ipso
          (modus aequans
            (Comparable.comparison.strict.specification
              negative_infinity_value
              positive_infinity_value),
            &computed).
      }
      ipso (disjoin _, &over).
  - let proof e :=
      modus aequans
        (Comparable.comparison.equality.reflection &v positive_infinity_value),
        (modus aequans (Assert.specification _), &above).
    ipso (disjoin (extensionality (Chronon.introduction &v &a) PositiveInfinity &e), _).
Qed.

End positive. (* infinity.positive *)

End infinity. (* infinity *)

Module construction. (* construction *)

(* construction.specification *)
Theorem specification
  : forall (v : Int64) . Assert (is_valid v) <-> forsome (c : Chronon) . make v = Some c.
Proof.
  intro v.
  simpl make in |- *.
  divide et impera.
  - intro a.
    exists (Chronon.introduction &v &a).
    ipso (Assert.guarding.evaluation _ _ &a).
  - intro h.
    match &h with | c e end.
    match (Assert.guarding.inversion _ _ _ &e) with | a _ end.
    ipso &a.
Qed.

End construction. (* construction *)

End Chronon. (* Chronon *)

Abbreviation Chronon := Chronon.T.

Export (notations) Chronon.

Existing Instance Chronon.comparable.
