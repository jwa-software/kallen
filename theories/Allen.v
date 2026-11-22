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

(* The 13 relations of Allen between two intervals, each answering in three
 * values. Time is counted in chronons and both ends of an interval belong to
 * it, so two intervals meet when the second starts at the chronon after the
 * end of the first, and one is before the other when a chronon lies between
 * them.
 *
 * A relation is a conjunction of comparisons of ends. Its answer is sound:
 * [Kleene3.true] holds for every pair of worlds and [Kleene3.false] for
 * none. It is not complete: a conjunction can be [Kleene3.unknown] although
 * every pair of worlds agrees, because each comparison is answered alone.
 *)
Module Allen. (* Allen *)

Local Open Scope kallen_chronon_scope.

(* For [a, b] and [c, d], with [s] the next chronon: [s b < c]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition before := fun (x : Interval) (y : Interval) .
  Instant.lt
    (Instant.saturating_successor (Interval.upper_end x))
    (Interval.lower_end y).

(* [b < c] and [c <= s b]. The first comparison is needed where [b] has no
 * next chronon: there [s b] is [b], and an interval that starts at [b] does
 * not meet this one.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition meets := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.upper_end x) (Interval.lower_end y))
    (Instant.le
      (Interval.lower_end y)
      (Instant.saturating_successor (Interval.upper_end x))).

(* [a < c], [c <= b] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition overlaps := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Kleene3.and
      (Instant.lt (Interval.lower_end x) (Interval.lower_end y))
      (Instant.le (Interval.lower_end y) (Interval.upper_end x)))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [a = c] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition starts := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [c < a] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition during := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.lower_end y) (Interval.lower_end x))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [c < a] and [b = d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition finishes := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.lower_end y) (Interval.lower_end x))
    (Instant.eq (Interval.upper_end x) (Interval.upper_end y)).

(* [a = c] and [b = d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition equals := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
    (Instant.eq (Interval.upper_end x) (Interval.upper_end y)).

(* The other six relations are the first six with the two intervals
 * exchanged, so every law of a relation is a law of its converse.
 *)

(* [Interval -> Interval -> Kleene3] *)
Definition after := fun (x : Interval) (y : Interval) . before y x.

(* [Interval -> Interval -> Kleene3] *)
Definition met_by := fun (x : Interval) (y : Interval) . meets y x.

(* [Interval -> Interval -> Kleene3] *)
Definition overlapped_by := fun (x : Interval) (y : Interval) . overlaps y x.

(* [Interval -> Interval -> Kleene3] *)
Definition started_by := fun (x : Interval) (y : Interval) . starts y x.

(* [Interval -> Interval -> Kleene3] *)
Definition contains := fun (x : Interval) (y : Interval) . during y x.

(* [Interval -> Interval -> Kleene3] *)
Definition finished_by := fun (x : Interval) (y : Interval) . finishes y x.

(* In the laws below [a] and [b] are a world of [x], and [c] and [d] a world
 * of [y]. No law asks that an interval is valid: an interval that has a
 * world has valid ends.
 *)

Module before. (* before *)

Module truth. (* before.truth *)

(* Soundness of [Kleene3.true]. If [x] is certainly before [y], then in every
 * world of [x] and every world of [y] the saturating successor of the end of
 * [x] precedes the start of [y].
 *)
(* before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      Chronon.saturating_successor b < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &t.
  ipso
    (Instant.lt.truth.soundness
      _ _ _ _
      &t
      (Instant.succession.saturating.completion _ _ &upper1)
      &lower2).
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
  ipso
    (Instant.lt.truth.narrowing
      (Instant.succession.saturating.refinement _ _ &upper1)
      &lower2
      &t).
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
      ~ (Chronon.saturating_successor b < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &f.
  ipso
    (Instant.lt.falsity.soundness
      _ _ _ _
      &f
      (Instant.succession.saturating.completion _ _ &upper1)
      &lower2).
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
  ipso
    (Instant.lt.falsity.narrowing
      (Instant.succession.saturating.validity _ &vu1)
      &vl2
      (Instant.succession.saturating.refinement _ _ &upper1)
      &lower2
      &f).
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
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare (Chronon.saturating_successor b) c).
Proof.
  intros a b c d.
  ipso (Instant.lt.determinate (Chronon.saturating_successor &b) &c).
Qed.

End before. (* before *)

Module meets. (* meets *)

Module truth. (* meets.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly meets [y], then in every
 * world of [x] and every world of [y] the end of [x] precedes the start of
 * [y], and the start of [y] does not exceed the saturating successor of the
 * end of [x].
 *)
(* meets.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      b < c /\ c <= Chronon.saturating_successor b.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl meets in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &upper1 &lower2),
      (Instant.le.truth.soundness
        _ _ _ _
        &t2
        &lower2
        (Instant.succession.saturating.completion _ _ &upper1))).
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
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl meets in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.narrowing &upper1 &lower2 &t1),
        (Instant.le.truth.narrowing
          &lower2
          (Instant.succession.saturating.refinement _ _ &upper1)
          &t2))).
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
      ~ (b < c /\ c <= Chronon.saturating_successor b).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl meets in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &upper1 &lower2 &p1).
  - ipso
      (Instant.le.falsity.soundness
        _ _ _ _
        &f2
        &lower2
        (Instant.succession.saturating.completion _ _ &upper1)
        &p2).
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
  match (Interval.validity.ends &x' &v1) with | _ vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 _ end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl meets in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.upper_end &x') (Interval.lower_end &y'))
          (Instant.le
            (Interval.lower_end &y')
            (Instant.saturating_successor (Interval.upper_end &x')))),
        (disjoin (Instant.lt.falsity.narrowing &vu1 &vl2 &upper1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.upper_end &x') (Interval.lower_end &y'))
          (Instant.le
            (Interval.lower_end &y')
            (Instant.saturating_successor (Interval.upper_end &x')))),
        (disjoin
          _,
          (Instant.le.falsity.narrowing
            &vl2
            (Instant.succession.saturating.validity _ &vu1)
            &lower2
            (Instant.succession.saturating.refinement _ _ &upper1)
            &f2))).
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
          (Comparable.lt Chronon.compare b c
           && Comparable.le Chronon.compare c (Chronon.saturating_successor b))%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &b &c)
      (Comparable.le Chronon.compare &c (Chronon.saturating_successor &b)))
    in |- *.
  leibniz <- (Instant.lt.determinate &b &c) in |- *.
  leibniz <- (Instant.le.determinate &c (Chronon.saturating_successor &b)) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End meets. (* meets *)

Module overlaps. (* overlaps *)

Module truth. (* overlaps.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly overlaps [y], then in every
 * world of [x] and every world of [y], [x] starts before [y], [y] starts no
 * later than [x] ends, and [x] ends before [y].
 *)
(* overlaps.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      (a < c /\ c <= b) /\ b < d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t12 t3 end.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t12) with | t1 t2 end.
  ipso
    (conjoin
      (conjoin
        (Instant.lt.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
        (Instant.le.truth.soundness _ _ _ _ &t2 &lower2 &upper1)),
      (Instant.lt.truth.soundness _ _ _ _ &t3 &upper1 &upper2)).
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
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t12 t3 end.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t12) with | t1 t2 end.
  let proof inner :=
    modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.narrowing &lower1 &lower2 &t1),
        (Instant.le.truth.narrowing &lower2 &upper1 &t2)).
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin &inner, (Instant.lt.truth.narrowing &upper1 &upper2 &t3))).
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
      ~ ((a < c /\ c <= b) /\ b < d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &f.
  simpl (~ _) in |- *.
  intro all.
  match &all with | p12 p3 end.
  match &p12 with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f12 | f3 end.
  - match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f12) with | f1 | f2 end.
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
    + ipso (Instant.le.falsity.soundness _ _ _ _ &f2 &lower2 &upper1 &p2).
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f3 &upper1 &upper2 &p3).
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
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f12 | f3 end.
  - lemma inner
      : Kleene3.and
          (Instant.lt (Interval.lower_end x') (Interval.lower_end y'))
          (Instant.le (Interval.lower_end y') (Interval.upper_end x'))
        = Kleene3.false.
    {
      match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f12) with
      | f1
      | f2
      end.
      - ipso
          (modus aequans
            (Kleene3.conjunction.falsity.specification
              (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
              (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))),
            (disjoin (Instant.lt.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f1), _)).
      - ipso
          (modus aequans
            (Kleene3.conjunction.falsity.specification
              (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
              (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))),
            (disjoin _, (Instant.le.falsity.narrowing &vl2 &vu1 &lower2 &upper1 &f2))).
    }
    ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Kleene3.and
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.le (Interval.lower_end &y') (Interval.upper_end &x')))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin &inner, _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Kleene3.and
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.le (Interval.lower_end &y') (Interval.upper_end &x')))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f3))).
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
          ((Comparable.lt Chronon.compare a c && Comparable.le Chronon.compare c b)
           && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &a &c && Comparable.le Chronon.compare &c &b)%bool
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &a &c)
      (Comparable.le Chronon.compare &c &b))
    in |- *.
  leibniz <- (Instant.lt.determinate &a &c) in |- *.
  leibniz <- (Instant.le.determinate &c &b) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End overlaps. (* overlaps *)

Module starts. (* starts *)

Module truth. (* starts.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly starts [y], then in every
 * world of [x] and every world of [y] both intervals start at the same
 * chronon and [x] ends before [y].
 *)
(* starts.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      a = c /\ b < d.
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
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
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
        (Instant.lt.truth.narrowing &upper1 &upper2 &t2))).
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
      ~ (a = c /\ b < d).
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
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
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
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.eq.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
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
          (Comparable.eq Chronon.compare a c && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.eq Chronon.compare &a &c)
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.eq.determinate &a &c) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End starts. (* starts *)

Module during. (* during *)

Module truth. (* during.truth *)

(* Soundness of [Kleene3.true]. If [x] is certainly during [y], then in every
 * world of [x] and every world of [y], [x] starts after [y] and ends before
 * [y].
 *)
(* during.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      c < a /\ b < d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl during in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &lower2 &lower1),
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] is certainly
 * during [y], it remains so when each interval is replaced by a refinement
 * of it. No validity is assumed.
 *)
(* during.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      during x y = Kleene3.true ->
      during x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl during in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.narrowing &lower2 &lower1 &t1),
        (Instant.lt.truth.narrowing &upper1 &upper2 &t2))).
Qed.

End truth. (* during.truth *)

Module falsity. (* during.falsity *)

(* Soundness of [Kleene3.false]. If [x] is certainly not during [y], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* during.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (c < a /\ b < d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl during in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower2 &lower1 &p1).
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] is certainly not
 * during [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* during.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      during x y = Kleene3.false ->
      during x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl during in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.lt.falsity.narrowing &vl2 &vl1 &lower2 &lower1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* during.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* during.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare c a && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &c &a)
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.lt.determinate &c &a) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End during. (* during *)

Module finishes. (* finishes *)

Module truth. (* finishes.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly finishes [y], then in every
 * world of [x] and every world of [y], [x] starts after [y] and both
 * intervals end at the same chronon.
 *)
(* finishes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      c < a /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl finishes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &lower2 &lower1),
      (Instant.eq.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly finishes
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* finishes.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      finishes x y = Kleene3.true ->
      finishes x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl finishes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.narrowing &lower2 &lower1 &t1),
        (Instant.eq.truth.narrowing &upper1 &upper2 &t2))).
Qed.

End truth. (* finishes.truth *)

Module falsity. (* finishes.falsity *)

(* Soundness of [Kleene3.false]. If [x] certainly does not finish [y], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* finishes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (c < a /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl finishes in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower2 &lower1 &p1).
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not finish [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* finishes.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      finishes x y = Kleene3.false ->
      finishes x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl finishes in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.lt.falsity.narrowing &vl2 &vl1 &lower2 &lower1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.eq.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* finishes.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* finishes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare c a && Comparable.eq Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &c &a)
      (Comparable.eq Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.lt.determinate &c &a) in |- *.
  leibniz <- (Instant.eq.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End finishes. (* finishes *)

Module equals. (* equals *)

Module truth. (* equals.truth *)

(* Soundness of [Kleene3.true]. If [x] certainly equals [y], then in every
 * world of [x] and every world of [y] both intervals start at the same
 * chronon and end at the same chronon.
 *)
(* equals.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals x y = Kleene3.true ->
      Interval.World x a b ->
      Interval.World y c d ->
      a = c /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl equals in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.eq.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
      (Instant.eq.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [x] certainly equals
 * [y], it remains so when each interval is replaced by a refinement of it.
 * No validity is assumed.
 *)
(* equals.truth.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      equals x y = Kleene3.true ->
      equals x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl equals in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.eq.truth.narrowing &lower1 &lower2 &t1),
        (Instant.eq.truth.narrowing &upper1 &upper2 &t2))).
Qed.

End truth. (* equals.truth *)

Module falsity. (* equals.falsity *)

(* Soundness of [Kleene3.false]. If [x] certainly does not equal [y], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* equals.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals x y = Kleene3.false ->
      Interval.World x a b ->
      Interval.World y c d ->
      ~ (a = c /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.World in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl equals in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [x] certainly does
 * not equal [y], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* equals.falsity.narrowing *)
Theorem narrowing
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      Interval.Refines x' x ->
      Interval.Refines y' y ->
      equals x y = Kleene3.false ->
      equals x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl equals in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.eq.falsity.narrowing &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.eq.falsity.narrowing &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* equals.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the answer is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* equals.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals
        (Interval.introduction (Instant.determinate a) (Instant.determinate b))
        (Interval.introduction (Instant.determinate c) (Instant.determinate d))
      = Kleene3.from_bool
          (Comparable.eq Chronon.compare a c && Comparable.eq Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.eq Chronon.compare &a &c)
      (Comparable.eq Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.eq.determinate &a &c) in |- *.
  leibniz <- (Instant.eq.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End equals. (* equals *)

End Allen. (* Allen *)
