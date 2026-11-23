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
From KAllen Require Import Interval.
From KAllen Require Import Allen.

(* The operators of CQL between two intervals, each returning one of three
 * values. An operator is written from the clause that the CQL specification
 * gives for it, as comparisons of ends joined by [Kleene3.and] and
 * [Kleene3.or], and it has the laws of a relation of Allen: its result is
 * sound for every pair of worlds, and exact on determinate ends.
 *
 * The comparisons are those of chronons. CQL compares two boundaries of a
 * coarser precision at that precision; here such a boundary is an instant
 * whose chronon is not known, so a result that CQL decides by precision can
 * be [Kleene3.unknown] here. The comparison by precision itself is [compare],
 * after the operators, with [equal], [less] and [less_or_equal] on it.
 *
 * Equality of two intervals in CQL is [Allen.equals].
 *)
Module Cql. (* Cql *)

Local Open Scope kallen_chronon_scope.
Local Open Scope kallen_interval_scope.

(* For [a, b] and [c, d]: [b < c]. Unlike the relation of Allen it holds
 * also when the two intervals meet.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition before := fun (x : Interval) (y : Interval) .
  Instant.lt (Interval.upper_end x) (Interval.lower_end y).

(* [b <= c]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition same_or_before := fun (x : Interval) (y : Interval) .
  Instant.le (Interval.upper_end x) (Interval.lower_end y).

(* [b] is the chronon before [c]: the relation of Allen. *)
(* [Interval -> Interval -> Kleene3] *)
Definition meets_before := fun (x : Interval) (y : Interval) . Allen.meets x y.

(* One of the two intervals ends at the chronon before the start of the
 * other.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition meets := fun (x : Interval) (y : Interval) .
  Kleene3.or (meets_before x y) (meets_before y x).

(* [c <= b] and [a <= d]: the two intervals share a chronon. *)
(* [Interval -> Interval -> Kleene3] *)
Definition overlaps := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.le (Interval.lower_end y) (Interval.upper_end x))
    (Instant.le (Interval.lower_end x) (Interval.upper_end y)).

(* The two intervals overlap and [a < c]. The specification says "starts
 * before it" and gives no comparison; it is read here as the strict one.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition overlaps_before := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (overlaps x y)
    (Instant.lt (Interval.lower_end x) (Interval.lower_end y)).

(* The two intervals overlap and [d < b], read as [overlaps_before] is. *)
(* [Interval -> Interval -> Kleene3] *)
Definition overlaps_after := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (overlaps x y)
    (Instant.lt (Interval.upper_end y) (Interval.upper_end x)).

(* [a = c] and [b <= d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition starts := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
    (Instant.le (Interval.upper_end x) (Interval.upper_end y)).

(* [c <= a] and [b = d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition ends := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.le (Interval.lower_end y) (Interval.lower_end x))
    (Instant.eq (Interval.upper_end x) (Interval.upper_end y)).

(* [a <= c] and [d <= b]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition includes := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.le (Interval.lower_end x) (Interval.lower_end y))
    (Instant.le (Interval.upper_end y) (Interval.upper_end x)).

(* [x] includes [y], and [a < c] or [d < b]. The specification says "and
 * they are not the same interval"; where [x] includes [y] that is one of the
 * two strict comparisons, and so no negation is needed.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition properly_includes := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (includes x y)
    (Kleene3.or
      (Instant.lt (Interval.lower_end x) (Interval.lower_end y))
      (Instant.lt (Interval.upper_end y) (Interval.upper_end x))).

(* The other five operators are five of the above with the two intervals
 * exchanged, so every law of an operator is a law of its converse.
 *)

(* [Interval -> Interval -> Kleene3] *)
Definition after := fun (x : Interval) (y : Interval) . before y x.

(* [Interval -> Interval -> Kleene3] *)
Definition same_or_after := fun (x : Interval) (y : Interval) . same_or_before y x.

(* [Interval -> Interval -> Kleene3] *)
Definition meets_after := fun (x : Interval) (y : Interval) . meets_before y x.

(* [Interval -> Interval -> Kleene3] *)
Definition included_in := fun (x : Interval) (y : Interval) . includes y x.

(* [Interval -> Interval -> Kleene3] *)
Definition properly_included_in := fun (x : Interval) (y : Interval) .
  properly_includes y x.

(* In the laws below [a] and [b] are a world of [x], and [c] and [d] a world
 * of [y]. No law asks that an interval is valid: an interval that has a
 * world has valid ends.
 *)

Module before. (* before *)

Module truth. (* before.truth *)

(* Soundness of [Kleene3.true]. If [before x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] the end of [x] precedes the
 * start of [y].
 *)
(* before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
      (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      b < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &t.
  ipso (Instant.lt.truth.soundness _ _ _ _ &t &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [before x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      before x y = Kleene3.true ->
      before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl before in &t.
  ipso (Instant.lt.truth.narrowing &upper1 &lower2 &t).
Qed.

End truth. (* before.truth *)

Module falsity. (* before.falsity *)

(* Soundness of [Kleene3.false]. If [before x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (b < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &f.
  ipso (Instant.lt.falsity.soundness _ _ _ _ &f &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [before x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      before x y = Kleene3.false ->
      before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | _ vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 _ end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl before in &f.
  ipso (Instant.lt.falsity.narrowing &vu1 &vl2 &upper1 &lower2 &f).
Qed.

End falsity. (* before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool (Comparable.lt Chronon.compare b c).
Proof.
  intros a b c d.
  ipso (Instant.lt.determinate &b &c).
Qed.

End before. (* before *)

Module same_or_before. (* same_or_before *)

Module truth. (* same_or_before.truth *)

(* Soundness of [Kleene3.true]. If [same_or_before x y] is [Kleene3.true],
 * then in every world of [x] and every world of [y] the end of [x] does not
 * exceed the start of [y].
 *)
(* same_or_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      b <= c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl same_or_before in &t.
  ipso (Instant.le.truth.soundness _ _ _ _ &t &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [same_or_before x y]
 * is [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* same_or_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      same_or_before x y = Kleene3.true ->
      same_or_before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl same_or_before in &t.
  ipso (Instant.le.truth.narrowing &upper1 &lower2 &t).
Qed.

End truth. (* same_or_before.truth *)

Module falsity. (* same_or_before.falsity *)

(* Soundness of [Kleene3.false]. If [same_or_before x y] is [Kleene3.false],
 * then the condition fails in every world of [x] and every world of [y].
 *)
(* same_or_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (b <= c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl same_or_before in &f.
  ipso (Instant.le.falsity.soundness _ _ _ _ &f &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [same_or_before x y]
 * is [Kleene3.false], it remains so when each interval is replaced by a
 * valid refinement of it.
 *)
(* same_or_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      same_or_before x y = Kleene3.false ->
      same_or_before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | _ vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 _ end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl same_or_before in &f.
  ipso (Instant.le.falsity.narrowing &vu1 &vl2 &upper1 &lower2 &f).
Qed.

End falsity. (* same_or_before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* same_or_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool (Comparable.le Chronon.compare b c).
Proof.
  intros a b c d.
  ipso (Instant.le.determinate &b &c).
Qed.

End same_or_before. (* same_or_before *)

Module meets_before. (* meets_before *)

Module truth. (* meets_before.truth *)

(* Soundness of [Kleene3.true]. If [meets_before x y] is [Kleene3.true], then
 * in every world of [x] and every world of [y] the end of [x] precedes the
 * start of [y], and the start of [y] does not exceed the saturating
 * successor of the end of [x].
 *)
(* meets_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      b < c /\ c <= Chronon.saturating_successor b.
Proof.
  intros x y a b c d t w1 w2.
  ipso (Allen.meets.truth.soundness &x &y &a &b &c &d &t &w1 &w2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [meets_before x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* meets_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      meets_before x y = Kleene3.true ->
      meets_before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  ipso (Allen.meets.truth.narrowing &r1 &r2 &t).
Qed.

End truth. (* meets_before.truth *)

Module falsity. (* meets_before.falsity *)

(* Soundness of [Kleene3.false]. If [meets_before x y] is [Kleene3.false],
 * then the condition fails in every world of [x] and every world of [y].
 *)
(* meets_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (b < c /\ c <= Chronon.saturating_successor b).
Proof.
  intros x y a b c d f w1 w2.
  ipso (Allen.meets.falsity.soundness &x &y &a &b &c &d &f &w1 &w2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [meets_before x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* meets_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      meets_before x y = Kleene3.false ->
      meets_before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  ipso (Allen.meets.falsity.narrowing &v1 &v2 &r1 &r2 &f).
Qed.

End falsity. (* meets_before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* meets_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare b c
           && Comparable.le Chronon.compare c (Chronon.saturating_successor b))%bool.
Proof.
  intros a b c d.
  ipso (Allen.meets.determinate &a &b &c &d).
Qed.

End meets_before. (* meets_before *)

Module meets. (* meets *)

Module truth. (* meets.truth *)

(* Soundness of [Kleene3.true]. If [meets x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] one of the two intervals ends at
 * the chronon before the start of the other.
 *)
(* meets.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      (b < c /\ c <= Chronon.saturating_successor b)
      \/ (d < a /\ a <= Chronon.saturating_successor d).
Proof.
  intros x y a b c d t w1 w2.
  simpl meets in &t.
  match (modus aequans (Kleene3.disjunction.truth.specification _ _), &t) with | t1 | t2 end.
  - ipso (disjoin (meets_before.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2), _).
  - ipso (disjoin _, (meets_before.truth.soundness &y &x &c &d &a &b &t2 &w2 &w1)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [meets x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* meets.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      meets x y = Kleene3.true ->
      meets x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl meets in &t.
  match (modus aequans (Kleene3.disjunction.truth.specification _ _), &t) with | t1 | t2 end.
  - ipso
      (modus aequans
        (Kleene3.disjunction.truth.specification
          (meets_before &x' &y')
          (meets_before &y' &x')),
        (disjoin (meets_before.truth.narrowing &r1 &r2 &t1), _)).
  - ipso
      (modus aequans
        (Kleene3.disjunction.truth.specification
          (meets_before &x' &y')
          (meets_before &y' &x')),
        (disjoin _, (meets_before.truth.narrowing &r2 &r1 &t2))).
Qed.

End truth. (* meets.truth *)

Module falsity. (* meets.falsity *)

(* Soundness of [Kleene3.false]. If [meets x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* meets.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ ((b < c /\ c <= Chronon.saturating_successor b)
         \/ (d < a /\ a <= Chronon.saturating_successor d)).
Proof.
  intros x y a b c d f w1 w2.
  simpl meets in &f.
  match (modus aequans (Kleene3.disjunction.falsity.specification _ _), &f) with | f1 f2 end.
  simpl (~ _) in |- *.
  intro either.
  match &either with | p1 | p2 end.
  - ipso (meets_before.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - ipso (meets_before.falsity.soundness &y &x &c &d &a &b &f2 &w2 &w1 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [meets x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* meets.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      meets x y = Kleene3.false ->
      meets x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  simpl meets in &f.
  match (modus aequans (Kleene3.disjunction.falsity.specification _ _), &f) with | f1 f2 end.
  ipso
    (modus aequans
      (Kleene3.disjunction.falsity.specification _ _),
      (conjoin
        (meets_before.falsity.narrowing &v1 &v2 &r1 &r2 &f1),
        (meets_before.falsity.narrowing &v2 &v1 &r2 &r1 &f2))).
Qed.

End falsity. (* meets.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* meets.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          ((Comparable.lt Chronon.compare b c
            && Comparable.le Chronon.compare c (Chronon.saturating_successor b))
           || (Comparable.lt Chronon.compare d a
               && Comparable.le Chronon.compare a (Chronon.saturating_successor d)))%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.disjunction
      (Comparable.lt Chronon.compare &b &c
       && Comparable.le Chronon.compare &c (Chronon.saturating_successor &b))%bool
      (Comparable.lt Chronon.compare &d &a
       && Comparable.le Chronon.compare &a (Chronon.saturating_successor &d))%bool)
    in |- *.
  leibniz <- (meets_before.determinate &a &b &c &d) in |- *.
  leibniz <- (meets_before.determinate &c &d &a &b) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End meets. (* meets *)

Module overlaps. (* overlaps *)

Module truth. (* overlaps.truth *)

(* Soundness of [Kleene3.true]. If [overlaps x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [y] starts no later than [x]
 * ends and [x] starts no later than [y] ends.
 *)
(* overlaps.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      c <= b /\ a <= d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.le.truth.soundness _ _ _ _ &t1 &lower2 &upper1),
      (Instant.le.truth.soundness _ _ _ _ &t2 &lower1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [overlaps x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* overlaps.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      overlaps x y = Kleene3.true ->
      overlaps x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl overlaps in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.le.truth.narrowing &lower2 &upper1 &t1),
        (Instant.le.truth.narrowing &lower1 &upper2 &t2))).
Qed.

End truth. (* overlaps.truth *)

Module falsity. (* overlaps.falsity *)

(* Soundness of [Kleene3.false]. If [overlaps x y] is [Kleene3.false], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* overlaps.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (c <= b /\ a <= d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f1 &lower2 &upper1 &p1).
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f2 &lower1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [overlaps x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* overlaps.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      overlaps x y = Kleene3.false ->
      overlaps x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl overlaps in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))
          (Instant.le (Interval.lower_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.le.falsity.narrowing &vl2 &vu1 &lower2 &upper1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))
          (Instant.le (Interval.lower_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.le.falsity.narrowing &vl1 &vu2 &lower1 &upper2 &f2))).
Qed.

End falsity. (* overlaps.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.le Chronon.compare c b && Comparable.le Chronon.compare a d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &c &b)
      (Comparable.le Chronon.compare &a &d))
    in |- *.
  leibniz <- (Instant.le.determinate &c &b) in |- *.
  leibniz <- (Instant.le.determinate &a &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End overlaps. (* overlaps *)

Module overlaps_before. (* overlaps_before *)

Module truth. (* overlaps_before.truth *)

(* Soundness of [Kleene3.true]. If [overlaps_before x y] is [Kleene3.true],
 * then in every world of [x] and every world of [y] the two intervals
 * overlap and [x] starts before [y].
 *)
(* overlaps_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      (c <= b /\ a <= d) /\ a < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl overlaps_before in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 _ end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  ipso
    (conjoin
      &shared,
      (Instant.lt.truth.soundness _ _ _ _ &t2 &lower1 &lower2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [overlaps_before x y]
 * is [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* overlaps_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      overlaps_before x y = Kleene3.true ->
      overlaps_before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl overlaps_before in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.narrowing &r1 &r2 &t1.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 _ end.
  match &r2 with | lower2 _ end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin &shared, (Instant.lt.truth.narrowing &lower1 &lower2 &t2))).
Qed.

End truth. (* overlaps_before.truth *)

Module falsity. (* overlaps_before.falsity *)

(* Soundness of [Kleene3.false]. If [overlaps_before x y] is [Kleene3.false],
 * then the condition fails in every world of [x] and every world of [y].
 *)
(* overlaps_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ ((c <= b /\ a <= d) /\ a < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl overlaps_before in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (overlaps.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.Completion in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | lower1 _ end.
    match &w2 with | ends2 _ end.
    match &ends2 with | lower2 _ end.
    ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &lower1 &lower2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [overlaps_before x y]
 * is [Kleene3.false], it remains so when each interval is replaced by a
 * valid refinement of it.
 *)
(* overlaps_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      overlaps_before x y = Kleene3.false ->
      overlaps_before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  simpl overlaps_before in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (overlaps &x' &y')
          (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))),
        (disjoin (overlaps.falsity.narrowing &v1 &v2 &r1 &r2 &f1), _)).
  - match (Interval.validity.ends &x' &v1) with | vl1 _ end.
    match (Interval.validity.ends &y' &v2) with | vl2 _ end.
    simpl Interval.Refines in &r1, &r2.
    match &r1 with | lower1 _ end.
    match &r2 with | lower2 _ end.
    ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (overlaps &x' &y')
          (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))),
        (disjoin _, (Instant.lt.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f2))).
Qed.

End falsity. (* overlaps_before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          ((Comparable.le Chronon.compare c b && Comparable.le Chronon.compare a d)
           && Comparable.lt Chronon.compare a c)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &c &b && Comparable.le Chronon.compare &a &d)%bool
      (Comparable.lt Chronon.compare &a &c))
    in |- *.
  leibniz <- (overlaps.determinate &a &b &c &d) in |- *.
  leibniz <- (Instant.lt.determinate &a &c) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End overlaps_before. (* overlaps_before *)

Module overlaps_after. (* overlaps_after *)

Module truth. (* overlaps_after.truth *)

(* Soundness of [Kleene3.true]. If [overlaps_after x y] is [Kleene3.true],
 * then in every world of [x] and every world of [y] the two intervals
 * overlap and [x] ends after [y].
 *)
(* overlaps_after.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      (c <= b /\ a <= d) /\ d < b.
Proof.
  intros x y a b c d t w1 w2.
  simpl overlaps_after in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | _ upper2 end.
  ipso
    (conjoin
      &shared,
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper2 &upper1)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [overlaps_after x y]
 * is [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* overlaps_after.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      overlaps_after x y = Kleene3.true ->
      overlaps_after x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl overlaps_after in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.narrowing &r1 &r2 &t1.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | _ upper2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin &shared, (Instant.lt.truth.narrowing &upper2 &upper1 &t2))).
Qed.

End truth. (* overlaps_after.truth *)

Module falsity. (* overlaps_after.falsity *)

(* Soundness of [Kleene3.false]. If [overlaps_after x y] is [Kleene3.false],
 * then the condition fails in every world of [x] and every world of [y].
 *)
(* overlaps_after.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ ((c <= b /\ a <= d) /\ d < b).
Proof.
  intros x y a b c d f w1 w2.
  simpl overlaps_after in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (overlaps.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.Completion in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | _ upper1 end.
    match &w2 with | ends2 _ end.
    match &ends2 with | _ upper2 end.
    ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper2 &upper1 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [overlaps_after x y]
 * is [Kleene3.false], it remains so when each interval is replaced by a
 * valid refinement of it.
 *)
(* overlaps_after.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      overlaps_after x y = Kleene3.false ->
      overlaps_after x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  simpl overlaps_after in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (overlaps &x' &y')
          (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x'))),
        (disjoin (overlaps.falsity.narrowing &v1 &v2 &r1 &r2 &f1), _)).
  - match (Interval.validity.ends &x' &v1) with | _ vu1 end.
    match (Interval.validity.ends &y' &v2) with | _ vu2 end.
    simpl Interval.Refines in &r1, &r2.
    match &r1 with | _ upper1 end.
    match &r2 with | _ upper2 end.
    ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (overlaps &x' &y')
          (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x'))),
        (disjoin _, (Instant.lt.falsity.narrowing &vu2 &vu1 &upper2 &upper1 &f2))).
Qed.

End falsity. (* overlaps_after.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps_after.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          ((Comparable.le Chronon.compare c b && Comparable.le Chronon.compare a d)
           && Comparable.lt Chronon.compare d b)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &c &b && Comparable.le Chronon.compare &a &d)%bool
      (Comparable.lt Chronon.compare &d &b))
    in |- *.
  leibniz <- (overlaps.determinate &a &b &c &d) in |- *.
  leibniz <- (Instant.lt.determinate &d &b) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End overlaps_after. (* overlaps_after *)

Module starts. (* starts *)

Module truth. (* starts.truth *)

(* Soundness of [Kleene3.true]. If [starts x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] both intervals start at the same
 * chronon and [x] ends no later than [y].
 *)
(* starts.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      a = c /\ b <= d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl starts in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.eq.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
      (Instant.le.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [starts x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* starts.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      starts x y = Kleene3.true ->
      starts x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl starts in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.eq.truth.narrowing &lower1 &lower2 &t1),
        (Instant.le.truth.narrowing &upper1 &upper2 &t2))).
Qed.

End truth. (* starts.truth *)

Module falsity. (* starts.falsity *)

(* Soundness of [Kleene3.false]. If [starts x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* starts.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (a = c /\ b <= d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl starts in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [starts x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* starts.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      starts x y = Kleene3.false ->
      starts x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl starts in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.le (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.eq.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.le (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.le.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* starts.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* starts.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.eq Chronon.compare a c && Comparable.le Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.eq Chronon.compare &a &c)
      (Comparable.le Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.eq.determinate &a &c) in |- *.
  leibniz <- (Instant.le.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End starts. (* starts *)

Module ends. (* ends *)

Module truth. (* ends.truth *)

(* Soundness of [Kleene3.true]. If [ends x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [x] starts no earlier than [y]
 * and both intervals end at the same chronon.
 *)
(* ends.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      c <= a /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl ends in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.le.truth.soundness _ _ _ _ &t1 &lower2 &lower1),
      (Instant.eq.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [ends x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* ends.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      ends x y = Kleene3.true ->
      ends x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl ends in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.le.truth.narrowing &lower2 &lower1 &t1),
        (Instant.eq.truth.narrowing &upper1 &upper2 &t2))).
Qed.

End truth. (* ends.truth *)

Module falsity. (* ends.falsity *)

(* Soundness of [Kleene3.false]. If [ends x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* ends.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (c <= a /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl ends in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f1 &lower2 &lower1 &p1).
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [ends x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* ends.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      ends x y = Kleene3.false ->
      ends x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl ends in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.le.falsity.narrowing &vl2 &vl1 &lower2 &lower1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.eq.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* ends.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* ends.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.le Chronon.compare c a && Comparable.eq Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &c &a)
      (Comparable.eq Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.le.determinate &c &a) in |- *.
  leibniz <- (Instant.eq.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End ends. (* ends *)

Module includes. (* includes *)

Module truth. (* includes.truth *)

(* Soundness of [Kleene3.true]. If [includes x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [x] starts no later than [y]
 * and ends no earlier than [y].
 *)
(* includes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      a <= c /\ d <= b.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl includes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.le.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
      (Instant.le.truth.soundness _ _ _ _ &t2 &upper2 &upper1)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [includes x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* includes.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      includes x y = Kleene3.true ->
      includes x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl includes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.le.truth.narrowing &lower1 &lower2 &t1),
        (Instant.le.truth.narrowing &upper2 &upper1 &t2))).
Qed.

End truth. (* includes.truth *)

Module falsity. (* includes.falsity *)

(* Soundness of [Kleene3.false]. If [includes x y] is [Kleene3.false], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* includes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (a <= c /\ d <= b).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl includes in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
  - ipso (Instant.le.falsity.soundness _ _ _ _ &f2 &upper2 &upper1 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [includes x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* includes.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      includes x y = Kleene3.false ->
      includes x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl includes in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.le (Interval.upper_end &y') (Interval.upper_end &x'))),
        (disjoin (Instant.le.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.le (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.le (Interval.upper_end &y') (Interval.upper_end &x'))),
        (disjoin _, (Instant.le.falsity.narrowing &vu2 &vu1 &upper2 &upper1 &f2))).
Qed.

End falsity. (* includes.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* includes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.le Chronon.compare a c && Comparable.le Chronon.compare d b)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &a &c)
      (Comparable.le Chronon.compare &d &b))
    in |- *.
  leibniz <- (Instant.le.determinate &a &c) in |- *.
  leibniz <- (Instant.le.determinate &d &b) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End includes. (* includes *)

Module properly_includes. (* properly_includes *)

Module truth. (* properly_includes.truth *)

(* Soundness of [Kleene3.true]. If [properly_includes x y] is
 * [Kleene3.true], then in every world of [x] and every world of [y], [x]
 * includes [y], and [x] starts before [y] or ends after [y].
 *)
(* properly_includes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      (a <= c /\ d <= b) /\ (a < c \/ d < b).
Proof.
  intros x y a b c d t w1 w2.
  simpl properly_includes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof inside := includes.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  match (modus aequans (Kleene3.disjunction.truth.specification _ _), &t2) with | t3 | t4 end.
  - ipso
      (conjoin
        &inside,
        (disjoin (Instant.lt.truth.soundness _ _ _ _ &t3 &lower1 &lower2), _)).
  - ipso
      (conjoin
        &inside,
        (disjoin _, (Instant.lt.truth.soundness _ _ _ _ &t4 &upper2 &upper1))).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If
 * [properly_includes x y] is [Kleene3.true], it remains so when each
 * interval is replaced by a refinement of it. No validity is assumed.
 *)
(* properly_includes.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      properly_includes x y = Kleene3.true ->
      properly_includes x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl properly_includes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof inside := includes.truth.narrowing &r1 &r2 &t1.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  lemma strict
    : Kleene3.or
        (Instant.lt (Interval.lower_end x') (Interval.lower_end y'))
        (Instant.lt (Interval.upper_end y') (Interval.upper_end x'))
      = Kleene3.true.
  {
    match (modus aequans (Kleene3.disjunction.truth.specification _ _), &t2) with | t3 | t4 end.
    - ipso
        (modus aequans
          (Kleene3.disjunction.truth.specification
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x'))),
          (disjoin (Instant.lt.truth.narrowing &lower1 &lower2 &t3), _)).
    - ipso
        (modus aequans
          (Kleene3.disjunction.truth.specification
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x'))),
          (disjoin _, (Instant.lt.truth.narrowing &upper2 &upper1 &t4))).
  }
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin &inside, &strict)).
Qed.

End truth. (* properly_includes.truth *)

Module falsity. (* properly_includes.falsity *)

(* Soundness of [Kleene3.false]. If [properly_includes x y] is
 * [Kleene3.false], then the condition fails in every world of [x] and every
 * world of [y].
 *)
(* properly_includes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ ((a <= c /\ d <= b) /\ (a < c \/ d < b)).
Proof.
  intros x y a b c d f w1 w2.
  simpl properly_includes in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (includes.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.Completion in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | lower1 upper1 end.
    match &w2 with | ends2 _ end.
    match &ends2 with | lower2 upper2 end.
    match (modus aequans (Kleene3.disjunction.falsity.specification _ _), &f2) with | f3 f4 end.
    match &p2 with | q1 | q2 end.
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f3 &lower1 &lower2 &q1).
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f4 &upper2 &upper1 &q2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If
 * [properly_includes x y] is [Kleene3.false], it remains so when each
 * interval is replaced by a valid refinement of it.
 *)
(* properly_includes.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      properly_includes x y = Kleene3.false ->
      properly_includes x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  simpl properly_includes in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (includes &x' &y')
          (Kleene3.or
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x')))),
        (disjoin (includes.falsity.narrowing &v1 &v2 &r1 &r2 &f1), _)).
  - match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
    match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
    simpl Interval.Refines in &r1, &r2.
    match &r1 with | lower1 upper1 end.
    match &r2 with | lower2 upper2 end.
    match (modus aequans (Kleene3.disjunction.falsity.specification _ _), &f2) with | f3 f4 end.
    let proof strict :=
      modus aequans
        (Kleene3.disjunction.falsity.specification _ _),
        (conjoin
          (Instant.lt.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f3),
          (Instant.lt.falsity.narrowing &vu2 &vu1 &upper2 &upper1 &f4)).
    ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (includes &x' &y')
          (Kleene3.or
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.lt (Interval.upper_end &y') (Interval.upper_end &x')))),
        (disjoin _, &strict)).
Qed.

End falsity. (* properly_includes.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* properly_includes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          ((Comparable.le Chronon.compare a c && Comparable.le Chronon.compare d b)
           && (Comparable.lt Chronon.compare a c || Comparable.lt Chronon.compare d b))%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.le Chronon.compare &a &c && Comparable.le Chronon.compare &d &b)%bool
      (Comparable.lt Chronon.compare &a &c || Comparable.lt Chronon.compare &d &b)%bool)
    in |- *.
  leibniz
    (Kleene3.conversion.disjunction
      (Comparable.lt Chronon.compare &a &c)
      (Comparable.lt Chronon.compare &d &b))
    in |- *.
  leibniz <- (includes.determinate &a &b &c &d) in |- *.
  leibniz <- (Instant.lt.determinate &a &c) in |- *.
  leibniz <- (Instant.lt.determinate &d &b) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End properly_includes. (* properly_includes *)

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

Module narrowing. (* equal.narrowing *)

(* [Kleene3.true] of [equal] does not survive narrowing, as it does for every
 * operator above. Take the 3rd and the 20th of May 2026. Read only down to
 * the month, both are May 2026, and [equal] returns [Kleene3.true]: a tie at
 * the month, where both values stop. Each day narrows its month, by
 * [PartialDateTime.truncation.refinement], and of the two days [equal]
 * returns [Kleene3.false].
 *)
(* equal.narrowing.counterexample *)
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

End narrowing. (* equal.narrowing *)

End equal. (* equal *)

End Cql. (* Cql *)
