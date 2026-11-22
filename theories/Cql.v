(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Data.Comparable.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From KAllen Require Import Chronon.
From KAllen Require Import Instant.
From KAllen Require Import Interval.
From KAllen Require Import Allen.

(* The operators of CQL between two intervals, each answering in three
 * values. An operator is written from the clause that the CQL specification
 * gives for it, as comparisons of ends joined by [Kleene3.and] and
 * [Kleene3.or], and it has the laws of a relation of Allen: its answer is
 * sound for every pair of worlds, and exact on determinate ends.
 *
 * The comparisons are those of chronons. CQL compares two boundaries of a
 * coarser precision at that precision; here such a boundary is an instant
 * whose chronon is not known, so an answer that CQL decides by precision can
 * be [Kleene3.unknown] here.
 *
 * Equality of two intervals in CQL is [Allen.equals].
 *)
Module Cql. (* Cql *)

Local Open Scope kallen_chronon_scope.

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

(* Soundness of [Kleene3.true]. If [x] is certainly before [y], then in every
 * world of [x] and every world of [y] the end of [x] precedes the start of
 * [y].
 *)
(* before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      b < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &t.
  ipso (Instant.lt.truth.soundness _ _ _ _ &t &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] is certainly
 * before [y], it remains so when each interval is replaced by a refinement
 * of it. No validity is assumed.
 *)
(* before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] is certainly not before [y], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (b < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &f.
  ipso (Instant.lt.falsity.soundness _ _ _ _ &f &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] is certainly not
 * before [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
      = Kleene3.from_bool (Comparable.lt Chronon.compare b c).
Proof.
  intros a b c d.
  ipso (Instant.lt.determinate &b &c).
Qed.

End before. (* before *)

Module same_or_before. (* same_or_before *)

Module truth. (* same_or_before.truth *)

(* Soundness of [Kleene3.true]. If [x] is certainly the same as or before
 * [y], then in every world of [x] and every world of [y] the end of [x] does
 * not exceed the start of [y].
 *)
(* same_or_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      b <= c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl same_or_before in &t.
  ipso (Instant.le.truth.soundness _ _ _ _ &t &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] is certainly the
 * same as or before [y], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* same_or_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] is certainly not the same as or
 * before [y], then the condition fails in every world of [x] and every world
 * of [y].
 *)
(* same_or_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (b <= c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl same_or_before in &f.
  ipso (Instant.le.falsity.soundness _ _ _ _ &f &upper1 &lower2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] is certainly not
 * the same as or before [y], it remains so when each interval is replaced by
 * a valid refinement of it.
 *)
(* same_or_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* same_or_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      same_or_before
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
      = Kleene3.from_bool (Comparable.le Chronon.compare b c).
Proof.
  intros a b c d.
  ipso (Instant.le.determinate &b &c).
Qed.

End same_or_before. (* same_or_before *)

Module meets_before. (* meets_before *)

Module truth. (* meets_before.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly meets [y] before it, then in
 * every world of [x] and every world of [y] the end of [x] precedes the
 * start of [y], and the start of [y] does not exceed the saturating
 * successor of the end of [x].
 *)
(* meets_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      b < c /\ c <= Chronon.saturating_successor b.
Proof.
  intros x y a b c d t w1 w2.
  ipso (Allen.meets.truth.soundness &x &y &a &b &c &d &t &w1 &w2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly meets
 * [y] before it, it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* meets_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      meets_before x y = Kleene3.true ->
      meets_before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  ipso (Allen.meets.truth.narrowing &r1 &r2 &t).
Qed.

End truth. (* meets_before.truth *)

Module falsity. (* meets_before.falsity *)

(* Soundness of [Kleene3.false]. If [x] certainly does not meet [y] before
 * it, then the condition fails in every world of [x] and every world of
 * [y].
 *)
(* meets_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (b < c /\ c <= Chronon.saturating_successor b).
Proof.
  intros x y a b c d f w1 w2.
  ipso (Allen.meets.falsity.soundness &x &y &a &b &c &d &f &w1 &w2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not meet [y] before it, it remains so when each interval is replaced by a
 * valid refinement of it.
 *)
(* meets_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      meets_before x y = Kleene3.false ->
      meets_before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  ipso (Allen.meets.falsity.narrowing &v1 &v2 &r1 &r2 &f).
Qed.

End falsity. (* meets_before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* meets_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets_before
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly meets [y], then in every
 * world of [x] and every world of [y] one of the two intervals ends at the
 * chronon before the start of the other.
 *)
(* meets.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      (b < c /\ c <= Chronon.saturating_successor b)
      \/ (d < a /\ a <= Chronon.saturating_successor d).
Proof.
  intros x y a b c d t w1 w2.
  simpl meets in &t.
  match (modus aequans (Kleene3.disjunction.truth.specification _ _), &t) with | t1 | t2 end.
  - ipso (disjoin (meets_before.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2), _).
  - ipso (disjoin _, (meets_before.truth.soundness &y &x &c &d &a &b &t2 &w2 &w1)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly meets
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* meets.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not meet [y], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* meets.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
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

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not meet [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* meets.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* meets.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly overlaps [y], then in every
 * world of [x] and every world of [y], [y] starts no later than [x] ends and
 * [x] starts no later than [y] ends.
 *)
(* overlaps.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      c <= b /\ a <= d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly overlaps
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* overlaps.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not overlap [y], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* overlaps.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (c <= b /\ a <= d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not overlap [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* overlaps.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly overlaps [y] before it, then
 * in every world of [x] and every world of [y] the two intervals overlap and
 * [x] starts before [y].
 *)
(* overlaps_before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      (c <= b /\ a <= d) /\ a < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl overlaps_before in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 _ end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  ipso
    (conjoin
      &shared,
      (Instant.lt.truth.soundness _ _ _ _ &t2 &lower1 &lower2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly overlaps
 * [y] before it, it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* overlaps_before.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not overlap [y] before
 * it, then the condition fails in every world of [x] and every world of
 * [y].
 *)
(* overlaps_before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ ((c <= b /\ a <= d) /\ a < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl overlaps_before in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (overlaps.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.World in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | lower1 _ end.
    match &w2 with | ends2 _ end.
    match &ends2 with | lower2 _ end.
    ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &lower1 &lower2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not overlap [y] before it, it remains so when each interval is replaced by
 * a valid refinement of it.
 *)
(* overlaps_before.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps_before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_before
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly overlaps [y] after it, then
 * in every world of [x] and every world of [y] the two intervals overlap and
 * [x] ends after [y].
 *)
(* overlaps_after.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      (c <= b /\ a <= d) /\ d < b.
Proof.
  intros x y a b c d t w1 w2.
  simpl overlaps_after in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof shared := overlaps.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | _ upper2 end.
  ipso
    (conjoin
      &shared,
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper2 &upper1)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly overlaps
 * [y] after it, it remains so when each interval is replaced by a refinement
 * of it. No validity is assumed.
 *)
(* overlaps_after.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not overlap [y] after
 * it, then the condition fails in every world of [x] and every world of
 * [y].
 *)
(* overlaps_after.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ ((c <= b /\ a <= d) /\ d < b).
Proof.
  intros x y a b c d f w1 w2.
  simpl overlaps_after in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (overlaps.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.World in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | _ upper1 end.
    match &w2 with | ends2 _ end.
    match &ends2 with | _ upper2 end.
    ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper2 &upper1 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not overlap [y] after it, it remains so when each interval is replaced by
 * a valid refinement of it.
 *)
(* overlaps_after.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps_after.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps_after
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly starts [y], then in every
 * world of [x] and every world of [y] both intervals start at the same
 * chronon and [x] ends no later than [y].
 *)
(* starts.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      a = c /\ b <= d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly starts
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* starts.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not start [y], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* starts.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (a = c /\ b <= d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not start [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* starts.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* starts.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly ends [y], then in every
 * world of [x] and every world of [y], [x] starts no earlier than [y] and
 * both intervals end at the same chronon.
 *)
(* ends.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      c <= a /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly ends
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* ends.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not end [y], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* ends.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (c <= a /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not end [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* ends.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* ends.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      ends
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly includes [y], then in every
 * world of [x] and every world of [y], [x] starts no later than [y] and ends
 * no earlier than [y].
 *)
(* includes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      a <= c /\ d <= b.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly includes
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* includes.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not include [y], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* includes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (a <= c /\ d <= b).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not include [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* includes.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* includes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      includes
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

(* Soundness of [Kleene3.true]. If [x] certainly properly includes [y], then
 * in every world of [x] and every world of [y], [x] includes [y], and [x]
 * starts before [y] or ends after [y].
 *)
(* properly_includes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      (a <= c /\ d <= b) /\ (a < c \/ d < b).
Proof.
  intros x y a b c d t w1 w2.
  simpl properly_includes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  let proof inside := includes.truth.soundness &x &y &a &b &c &d &t1 &w1 &w2.
  simpl Interval.World in &w1, &w2.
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

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly properly
 * includes [y], it remains so when each interval is replaced by a refinement
 * of it. No validity is assumed.
 *)
(* properly_includes.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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

(* Soundness of [Kleene3.false]. If [x] certainly does not properly include
 * [y], then the condition fails in every world of [x] and every world of
 * [y].
 *)
(* properly_includes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ ((a <= c /\ d <= b) /\ (a < c \/ d < b)).
Proof.
  intros x y a b c d f w1 w2.
  simpl properly_includes in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (includes.falsity.soundness &x &y &a &b &c &d &f1 &w1 &w2 &p1).
  - simpl Interval.World in &w1, &w2.
    match &w1 with | ends1 _ end.
    match &ends1 with | lower1 upper1 end.
    match &w2 with | ends2 _ end.
    match &ends2 with | lower2 upper2 end.
    match (modus aequans (Kleene3.disjunction.falsity.specification _ _), &f2) with | f3 f4 end.
    match &p2 with | q1 | q2 end.
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f3 &lower1 &lower2 &q1).
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f4 &upper2 &upper1 &q2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not properly include [y], it remains so when each interval is replaced by
 * a valid refinement of it.
 *)
(* properly_includes.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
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
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* properly_includes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      properly_includes
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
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

End Cql. (* Cql *)
