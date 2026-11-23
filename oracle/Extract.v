(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

(* The extraction plugin ships with Rocq in [Corelib], apart from its
 * standard library, so loading it brings in nothing but the command.
 *)
From Corelib Require Extraction.
From JW Require Import Data.All.
From KAllen Require Import Chronon.
From KAllen Require Import Instant.
From KAllen Require Import Time.
From KAllen Require Import CivilTime.
From KAllen Require Import Precision.
From KAllen Require Import PartialDateTime.
From KAllen Require Import Interval.
From KAllen Require Import Allen.
From KAllen Require Import Operator.
From KAllen Require Import Cql.
From KAllen Require Import Index.

(* Each name below is a module, and also the prefix of the abbreviation of
 * the same name inside it, as [Chronon.Chronon]; extraction warns of the two
 * readings and takes the module, which is the one meant.
 *)
Set Warnings "-extraction-ambiguous-name".

(* The files land beside this one in the build directory, which is where dune
 * looks for them; extraction warns that it chose that directory by default.
 *)
Set Warnings "-extraction-default-directory".

Extraction Language OCaml.

(* Four types become their OCaml counterparts, and no number does: a chronon
 * stays the structure the proofs are about, so the extracted code computes
 * with nothing that was not proved. Each mapping is trusted: the
 * constructors are paired with the OCaml ones by position, in the order the
 * [Inductive] declares them. A wrong order for [Option], [Product] or [List]
 * fails to compile; for [Bool] it would compile and swap [true] and [false],
 * which the test of the oracle would catch.
 *)
Extract Inductive JW.Data.Base.Bool.Bool.T       => "bool"   [ "true" "false" ].
Extract Inductive JW.Data.Option.Option.T        => "option" [ "None" "Some" ].
Extract Inductive JW.Data.Product.Product.T      => "( * )"  [ "(,)" ].
Extract Inductive JW.Data.Collection.List.List.T => "list"   [ "[]" "(::)" ].

(* Every module of this library, and the modules of [JW] whose values the
 * oracle builds or reads at its border, into one file [KAllen.ml]. The
 * proofs are erased: a chronon becomes the [Int64] it holds.
 *)
Extraction "KAllen.ml"
  JW.Data.Base.Kleene3.Kleene3
  JW.Data.Number.Binary.Bin.Bin
  JW.Data.Number.Binary.Bin0.Bin0
  JW.Data.Number.Binary.SignedBin.SignedBin
  JW.Data.Machine.Int64.Int64
  JW.Data.Calendar.Month.Month
  JW.Data.Calendar.Gregorian.Date.Date
  KAllen.Chronon.Chronon
  KAllen.Instant.Instant
  KAllen.Time.Time
  KAllen.CivilTime.CivilTime
  KAllen.Precision.Precision
  KAllen.PartialDateTime.PartialDateTime
  KAllen.Interval.Interval
  KAllen.Allen.Allen
  KAllen.Operator.Operator
  KAllen.Cql.Cql
  KAllen.Index.Index.
