(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.

Declare Scope kallen_precision_scope.
Delimit Scope kallen_precision_scope with precision.

(* A precision is the finest unit of a date-time that is read, from the year
 * down to the microsecond.
 *)
Module Precision. (* Precision *)

Local Open Scope jw_bin0_scope.
Local Open Scope jw_bin_decimal_scope.

(* The ctors in the order from the coarsest to the finest. *)
Inductive T : Type :=
  | Year        : T
  | Month       : T
  | Day         : T
  | Hour        : T
  | Minute      : T
  | Second      : T
  | Millisecond : T
  | Microsecond : T.

Abbreviation Precision := T.

(* The place of a precision from the coarsest, [Year] being 0. *)
(* [Precision -> Bin0] *)
Definition to_b0 := fun (p : Precision) .
  match p with
  | Year        => Bin0.Zero
  | Month       => Bin0.Positive 1
  | Day         => Bin0.Positive 2
  | Hour        => Bin0.Positive 3
  | Minute      => Bin0.Positive 4
  | Second      => Bin0.Positive 5
  | Millisecond => Bin0.Positive 6
  | Microsecond => Bin0.Positive 7
  end.

(* [Bin0 -> Option Precision] *)
Definition from_b0 := fun (n : Bin0) .
  match n with
  | Bin0.Zero       => Some Year
  | Bin0.Positive 1 => Some Month
  | Bin0.Positive 2 => Some Day
  | Bin0.Positive 3 => Some Hour
  | Bin0.Positive 4 => Some Minute
  | Bin0.Positive 5 => Some Second
  | Bin0.Positive 6 => Some Millisecond
  | Bin0.Positive 7 => Some Microsecond
  | _               => None
  end.

(* The order is the order of the places: the coarser precision comes
 * first.
 *)
(* [Precision -> Precision -> Comparison] *)
Definition compare := fun (p1 : Precision) (p2 : Precision) .
  Bin0.compare (to_b0 p1) (to_b0 p2).

(* [Precision -> Precision -> Prop] *)
Definition LessThan := fun (p1 : Precision) (p2 : Precision) .
  to_b0 p1 < to_b0 p2.

Notation "p1 < p2" := (LessThan p1 p2) (only parsing)
  : kallen_precision_scope.

(* [Precision -> Precision -> Prop] *)
Definition LessOrEqual := fun (p1 : Precision) (p2 : Precision) .
  p1 = p2 \/ LessThan p1 p2.

Notation "p1 <= p2" := (LessOrEqual p1 p2) (only parsing)
  : kallen_precision_scope.

Notation "p1 > p2" := (LessThan p2 p1) (only parsing)
  : kallen_precision_scope.
Notation "p1 >= p2" := (LessOrEqual p2 p1) (only parsing)
  : kallen_precision_scope.

Module conversion. (* conversion *)

(* conversion.retraction *)
Theorem retraction : forall (p : Precision) . from_b0 (to_b0 p) = Some p.
Proof.
  intro p.
  match &p with | | | | | | | | end; ipso (Identity.reflexivity _).
Qed.

(* A place names one precision: [from_b0] gives it back. *)
(* conversion.injectivity *)
Theorem injectivity
  : forall {p1 : Precision} {p2 : Precision} . to_b0 p1 = to_b0 p2 -> p1 = p2.
Proof.
  intros p1 p2 e.
  let proof f := congru from_b0, &e.
  leibniz (retraction &p1), (retraction &p2) in &f.
  ipso (Option.some.injectivity &f).
Qed.

End conversion. (* conversion *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {p1 : Precision} {p2 : Precision} {p3 : Precision} .
      (p1 < p2)%precision -> (p2 < p3)%precision -> (p1 < p3)%precision.
Proof.
  intros p1 p2 p3 h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (Bin0.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (p1 : Precision) (p2 : Precision) .
      (compare p1 p2 = Comparison.Lt <-> (p1 < p2)%precision)
      /\ (compare p1 p2 = Comparison.Eq <-> p1 = p2).
Proof.
  intros p1 p2.
  simpl compare, LessThan in |- *.
  match (Bin0.comparison.specification (to_b0 &p1) (to_b0 &p2)) with
  | strict equality
  end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru to_b0, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (p1 : Precision) (p2 : Precision) .
      compare p1 p2 = Comparison.transpose (compare p2 p1).
Proof.
  intros p1 p2.
  simpl compare in |- *.
  ipso (Bin0.comparison.antisymmetry (to_b0 &p1) (to_b0 &p2)).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare LessThan :=
  {| Comparable.transitivity := @order.strict.transitivity
  ; Comparable.specification := comparison.specification
  ; Comparable.antisymmetry := comparison.antisymmetry |}.

End Precision. (* Precision *)

Abbreviation Precision := Precision.T.

Export (notations) Precision.

Existing Instance Precision.comparable.
