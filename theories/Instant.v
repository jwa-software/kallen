(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Data.Comparable.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From KAllen Require Import Chronon.

Declare Scope kallen_instant_scope.
Delimit Scope kallen_instant_scope with instant.

(* The mirror image of [[=], with the better known value on the left. *)
Reserved Notation "x =] y"
  (at level 70, no associativity).

(* An instant is a time point that is known only up to a range: the earliest
 * and the latest chronon it can be. A comparison of two instants returns one
 * of three values, and it is [unknown] when the two ranges do not decide it.
 *)
Module Instant. (* Instant *)

Local Open Scope kallen_chronon_scope.

(* The earliest chronon, then the latest. The type does not ask that the
 * earliest comes first: [is_valid] tests it, and each law states whether it
 * needs it.
 *)
Inductive T : Type :=
  | introduction
    : Chronon -> Chronon -> T.

Abbreviation Instant := T.

(* [Instant -> Chronon] *)
Definition earliest := fun (i : Instant) .
  match i with
  | Instant.introduction e _ => e
  end.

(* [Instant -> Chronon] *)
Definition latest := fun (i : Instant) .
  match i with
  | Instant.introduction _ l => l
  end.

(* The earliest chronon is not after the latest. *)
(* [Instant -> Bool] *)
Definition is_valid := fun (i : Instant) .
  Comparable.le Chronon.compare (earliest i) (latest i).

(* The instant that is known to be [c]. *)
(* [Chronon -> Instant] *)
Definition determinate := fun (c : Chronon) . Instant.introduction c c.

(* [Instant -> Bool] *)
Definition is_determinate := fun (i : Instant) .
  Comparable.eq Chronon.compare (earliest i) (latest i).

(* [c] is a chronon that [i] can be. *)
(* [Instant -> Chronon -> Prop] *)
Definition Completion := fun (i : Instant) (c : Chronon) .
  earliest i <= c /\ c <= latest i.

(* [i1] is known at least as well as [i2]: its range lies inside. *)
(* [Instant -> Instant -> Prop] *)
Definition Refines := fun (i1 : Instant) (i2 : Instant) .
  earliest i2 <= earliest i1 /\ latest i1 <= latest i2.

(* The order of information, as [Kleene3] writes it for a result: [i1 [= i2]
 * says that [i1] is known no better than [i2], which is that [i2] refines
 * [i1].
 *)
Notation "i1 [= i2" := (Refines i2 i1) (only parsing)
  : kallen_instant_scope.
Notation "i1 =] i2" := (Refines i1 i2) (only parsing)
  : kallen_instant_scope.

Local Open Scope kallen_instant_scope.

(* The three comparisons follow the rules that CQL gives for two
 * uncertainties. Each tests first for [Kleene3.true], then for
 * [Kleene3.false].
 *)

(* [Kleene3.true] when all of [i1] is before all of [i2], [Kleene3.false]
 * when none of it is.
 *)
(* [Instant -> Instant -> Kleene3] *)
Definition lt := fun (i1 : Instant) (i2 : Instant) .
  match Chronon.compare (latest i1) (earliest i2) with
  | Comparison.Lt => Kleene3.true
  | Comparison.Eq | Comparison.Gt =>
      match Chronon.compare (earliest i1) (latest i2) with
      | Comparison.Lt => Kleene3.unknown
      | Comparison.Eq | Comparison.Gt => Kleene3.false
      end
  end.

(* [Instant -> Instant -> Kleene3] *)
Definition le := fun (i1 : Instant) (i2 : Instant) .
  match Chronon.compare (latest i1) (earliest i2) with
  | Comparison.Lt | Comparison.Eq => Kleene3.true
  | Comparison.Gt =>
      match Chronon.compare (earliest i1) (latest i2) with
      | Comparison.Lt | Comparison.Eq => Kleene3.unknown
      | Comparison.Gt => Kleene3.false
      end
  end.

(* [Kleene3.true] when both instants are one and the same chronon,
 * [Kleene3.false] when the two ranges share no chronon. This is the CQL
 * rule, written as two comparisons.
 *)
(* [Instant -> Instant -> Kleene3] *)
Definition eq := fun (i1 : Instant) (i2 : Instant) .
  Kleene3.and (le i1 i2) (le i2 i1).

(* Both chronons one step later, [None] when either has no next chronon. *)
(* [Instant -> Option Instant] *)
Definition successor := fun (i : Instant) .
  match Chronon.successor (earliest i) with
  | None   => None
  | Some e =>
      match Chronon.successor (latest i) with
      | None   => None
      | Some l => Some (Instant.introduction e l)
      end
  end.

(* Both chronons one step earlier. *)
(* [Instant -> Option Instant] *)
Definition predecessor := fun (i : Instant) .
  match Chronon.predecessor (earliest i) with
  | None   => None
  | Some e =>
      match Chronon.predecessor (latest i) with
      | None   => None
      | Some l => Some (Instant.introduction e l)
      end
  end.

(* Both chronons one step later, each staying where it is when it has no
 * next chronon.
 *)
(* [Instant -> Instant] *)
Definition saturating_successor := fun (i : Instant) .
  Instant.introduction
    (Chronon.saturating_successor (earliest i))
    (Chronon.saturating_successor (latest i)).

(* The least range that holds both ranges. *)
(* [Instant -> Instant -> Instant] *)
Definition span := fun (i1 : Instant) (i2 : Instant) .
  Instant.introduction
    (Comparable.min Chronon.compare (earliest i1) (earliest i2))
    (Comparable.max Chronon.compare (latest i1) (latest i2)).

(* The part that both ranges share. When they share no chronon the result
 * has its earliest chronon after its latest, and is not valid.
 *)
(* [Instant -> Instant -> Instant] *)
Definition intersection := fun (i1 : Instant) (i2 : Instant) .
  Instant.introduction
    (Comparable.max Chronon.compare (earliest i1) (earliest i2))
    (Comparable.min Chronon.compare (latest i1) (latest i2)).

Module succession. (* succession *)

(* succession.validity *)
Theorem validity
  : forall (i : Instant) (j : Instant) .
      is_valid i = true -> successor i = Some j -> is_valid j = true.
Proof.
  intros i j valid.
  simpl is_valid in &valid.
  let proof w :=
    modus aequans (Comparable.order.reflection (earliest &i) (latest &i)), &valid.
  simpl successor in |- *.
  match (Chronon.successor (earliest &i)) with | None | Some e end |- se.
  - intro h.
    ex &h quodlibet.
  - match (Chronon.successor (latest &i)) with | None | Some l end |- sl.
    + intro h.
      ex &h quodlibet.
    + intro h.
      leibniz <- (Option.some.injectivity &h) in |- *.
      ipso
        (modus aequans
          (Comparable.order.reflection &e &l),
          (Chronon.succession.monotonicity _ _ _ _ &w &se &sl)).
Qed.

Module saturating. (* succession.saturating *)

(* succession.saturating.validity *)
Theorem validity
  : forall (i : Instant) .
      is_valid i = true -> is_valid (saturating_successor i) = true.
Proof.
  intros i valid.
  simpl is_valid in &valid.
  let proof w :=
    modus aequans (Comparable.order.reflection (earliest &i) (latest &i)), &valid.
  ipso
    (modus aequans
      (Comparable.order.reflection
        (Chronon.saturating_successor (earliest &i))
        (Chronon.saturating_successor (latest &i))),
      (Chronon.succession.saturating.monotonicity _ _ &w)).
Qed.

(* The step of a completion is a completion of the step. *)
(* succession.saturating.completion *)
Theorem completion
  : forall (i : Instant) (c : Chronon) .
      Completion i c ->
      Completion (saturating_successor i) (Chronon.saturating_successor c).
Proof.
  intros i c k.
  simpl Completion in &k |- *.
  match &k with | lower upper end.
  ipso
    (conjoin
      (Chronon.succession.saturating.monotonicity _ _ &lower),
      (Chronon.succession.saturating.monotonicity _ _ &upper)).
Qed.

(* succession.saturating.refinement *)
Theorem refinement
  : forall (i1 : Instant) (i2 : Instant) .
      i2 [= i1 -> saturating_successor i2 [= saturating_successor i1.
Proof.
  intros i1 i2 r.
  simpl Refines in &r |- *.
  match &r with | lower upper end.
  ipso
    (conjoin
      (Chronon.succession.saturating.monotonicity _ _ &lower),
      (Chronon.succession.saturating.monotonicity _ _ &upper)).
Qed.

End saturating. (* succession.saturating *)

End succession. (* succession *)

Module precession. (* precession *)

(* precession.validity *)
Theorem validity
  : forall (i : Instant) (j : Instant) .
      is_valid i = true -> predecessor i = Some j -> is_valid j = true.
Proof.
  intros i j valid.
  simpl is_valid in &valid.
  let proof w :=
    modus aequans (Comparable.order.reflection (earliest &i) (latest &i)), &valid.
  simpl predecessor in |- *.
  match (Chronon.predecessor (earliest &i)) with | None | Some e end |- se.
  - intro h.
    ex &h quodlibet.
  - match (Chronon.predecessor (latest &i)) with | None | Some l end |- sl.
    + intro h.
      ex &h quodlibet.
    + intro h.
      leibniz <- (Option.some.injectivity &h) in |- *.
      ipso
        (modus aequans
          (Comparable.order.reflection &e &l),
          (Chronon.precession.monotonicity _ _ _ _ &w &se &sl)).
Qed.

End precession. (* precession *)

Module refinement. (* refinement *)

(* refinement.reflexivity *)
Theorem reflexivity : forall (i : Instant) . i [= i.
Proof.
  intro i.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Comparable.order.reflexivity (earliest &i)),
      (Comparable.order.reflexivity (latest &i))).
Qed.

(* refinement.transitivity *)
Theorem transitivity
  : forall {i1 : Instant} {i2 : Instant} {i3 : Instant} .
      i1 [= i2 -> i2 [= i3 -> i1 [= i3.
Proof.
  intros i1 i2 i3 h k.
  simpl Refines in &h, &k |- *.
  match &h with | lower1 upper1 end.
  match &k with | lower2 upper2 end.
  ipso
    (conjoin
      (Comparable.order.transitivity _ _ _ &lower1 &lower2),
      (Comparable.order.transitivity _ _ _ &upper2 &upper1)).
Qed.

End refinement. (* refinement *)

Module span. (* span *)

Module left. (* span.left *)

(* span.left.refinement *)
Theorem refinement
  : forall (i1 : Instant) (i2 : Instant) . span i1 i2 [= i1.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Comparable.minimum.left.projection (earliest &i1) (earliest &i2)),
      (Comparable.maximum.left.injection (latest &i1) (latest &i2))).
Qed.

End left. (* span.left *)

Module right. (* span.right *)

(* span.right.refinement *)
Theorem refinement
  : forall (i1 : Instant) (i2 : Instant) . span i1 i2 [= i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Comparable.minimum.right.projection (earliest &i1) (earliest &i2)),
      (Comparable.maximum.right.injection (latest &i1) (latest &i2))).
Qed.

End right. (* span.right *)

End span. (* span *)

Module intersection. (* intersection *)

Module left. (* intersection.left *)

(* intersection.left.refinement *)
Theorem refinement
  : forall (i1 : Instant) (i2 : Instant) . i1 [= intersection i1 i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Comparable.maximum.left.injection (earliest &i1) (earliest &i2)),
      (Comparable.minimum.left.projection (latest &i1) (latest &i2))).
Qed.

End left. (* intersection.left *)

Module right. (* intersection.right *)

(* intersection.right.refinement *)
Theorem refinement
  : forall (i1 : Instant) (i2 : Instant) . i2 [= intersection i1 i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Comparable.maximum.right.injection (earliest &i1) (earliest &i2)),
      (Comparable.minimum.right.projection (latest &i1) (latest &i2))).
Qed.

End right. (* intersection.right *)

End intersection. (* intersection *)

Module completion. (* completion *)

(* An instant that has a completion is valid. *)
(* completion.validity *)
Theorem validity
  : forall (i : Instant) (c : Chronon) . Completion i c -> is_valid i = true.
Proof.
  intros i c k.
  simpl Completion in &k.
  match &k with | lower upper end.
  simpl is_valid in |- *.
  ipso
    (modus aequans
      (Comparable.order.reflection (earliest &i) (latest &i)),
      (Comparable.order.transitivity _ _ _ &lower &upper)).
Qed.

End completion. (* completion *)

Module lt. (* lt *)

Module truth. (* lt.truth *)

(* lt.truth.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      lt i1 i2 = Kleene3.true <-> latest i1 < earliest i2.
Proof.
  intros i1 i2.
  simpl lt in |- *.
  match (Chronon.compare (latest &i1) (earliest &i2)) with | | | end |- c.
  - divide et impera.
    + intro e.
      ipso
        (modus aequans
          (Comparable.comparison.strict.specification (latest &i1) (earliest &i2)),
          &c).
    + intro h.
      quod idem est.
  - divide et impera.
    + match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end; intro e; ex &e quodlibet.
    + intro h.
      let proof e :=
        modus aequans
          (Comparable.comparison.equality.specification (latest &i1) (earliest &i2)),
          &c.
      leibniz &e in &h.
      ex (Comparable.order.strict.irreflexivity _ &h) quodlibet.
  - divide et impera.
    + match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end; intro e; ex &e quodlibet.
    + intro h.
      let proof g :=
        modus aequans
          (Comparable.comparison.strict.transposition.specification
            (latest &i1)
            (earliest &i2)),
          &c.
      ex (Comparable.order.strict.asymmetry _ _ &h &g) quodlibet.
Qed.

(* The latest chronon of [i1] and the earliest of [i2] are the pair that is
 * closest to failing, and for a valid instant both are completions.
 *)
(* lt.truth.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (lt i1 i2 = Kleene3.true
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> c1 < c2).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro t.
    let proof h := modus aequans (reflection &i1 &i2), &t.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | _ upper end.
    match &k2 with | lower _ end.
    ipso
      (Comparable.order.mixed.right.transitivity
        (Comparable.order.mixed.left.transitivity &upper &h)
        &lower).
  - intro all.
    lemma k1 : Completion i1 (latest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin &w1, (Comparable.order.reflexivity (latest &i1))).
    }
    lemma k2 : Completion i2 (earliest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i2)), &w2).
    }
    ipso (modus aequans (reflection &i1 &i2), (&all _ _ &k1 &k2)).
Qed.

(* Truth needs no valid instant: it rests on one inequality, and a refinement
 * moves both of its sides the right way.
 *)
(* lt.truth.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      i1 [= j1 ->
      i2 [= j2 ->
      lt i1 i2 = Kleene3.true ->
      lt j1 j2 = Kleene3.true.
Proof.
  intros i1 i2 j1 j2 r1 r2 t.
  simpl Refines in &r1, &r2.
  match &r1 with | _ upper end.
  match &r2 with | lower _ end.
  let proof h := modus aequans (reflection &i1 &i2), &t.
  ipso
    (modus aequans
      (reflection &j1 &j2),
      (Comparable.order.mixed.right.transitivity
        (Comparable.order.mixed.left.transitivity &upper &h)
        &lower)).
Qed.

(* One half of [specification]. It asks for no valid instant, because an
 * instant that has a completion is valid.
 *)
(* lt.truth.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      lt i1 i2 = Kleene3.true -> Completion i1 c1 -> Completion i2 c2 -> c1 < c2.
Proof.
  intros i1 i2 c1 c2 t k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &t.
  ipso (&all &c1 &c2 &k1 &k2).
Qed.

End truth. (* lt.truth *)

Module falsity. (* lt.falsity *)

(* The first inequality says that the test for [Kleene3.true] failed. It
 * follows from the second for valid instants, and not otherwise.
 *)
(* lt.falsity.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      lt i1 i2 = Kleene3.false
      <-> earliest i2 <= latest i1 /\ latest i2 <= earliest i1.
Proof.
  intros i1 i2.
  simpl lt in |- *.
  match (Chronon.compare (latest &i1) (earliest &i2)) with | | | end |- c.
  - let proof s :=
      modus aequans
        (Comparable.comparison.strict.specification (latest &i1) (earliest &i2)),
        &c.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | first _ end.
      ex
        (Comparable.order.strict.irreflexivity
          _
          (Comparable.order.mixed.left.transitivity &first &s))
        quodlibet.
  - let proof e1 :=
      modus aequans
        (Comparable.comparison.equality.specification (latest &i1) (earliest &i2)),
        &c.
    lemma first : earliest i2 <= latest i1.
    {
      ipso (disjoin (symm &e1), _).
    }
    match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end |- d.
    + let proof s :=
        modus aequans
          (Comparable.comparison.strict.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro h.
        match &h with | _ second end.
        ex
          (Comparable.order.strict.irreflexivity
            _
            (Comparable.order.mixed.left.transitivity &second &s))
          quodlibet.
    + let proof e2 :=
        modus aequans
          (Comparable.comparison.equality.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ipso (conjoin &first, (disjoin (symm &e2), _)).
      * intro h.
        quod idem est.
    + let proof g2 :=
        modus aequans
          (Comparable.comparison.strict.transposition.specification
            (earliest &i1)
            (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ipso (conjoin &first, (disjoin _, &g2)).
      * intro h.
        quod idem est.
  - let proof g1 :=
      modus aequans
        (Comparable.comparison.strict.transposition.specification
          (latest &i1)
          (earliest &i2)),
        &c.
    lemma first : earliest i2 <= latest i1.
    {
      ipso (disjoin _, &g1).
    }
    match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end |- d.
    + let proof s :=
        modus aequans
          (Comparable.comparison.strict.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro h.
        match &h with | _ second end.
        ex
          (Comparable.order.strict.irreflexivity
            _
            (Comparable.order.mixed.left.transitivity &second &s))
          quodlibet.
    + let proof e2 :=
        modus aequans
          (Comparable.comparison.equality.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ipso (conjoin &first, (disjoin (symm &e2), _)).
      * intro h.
        quod idem est.
    + let proof g2 :=
        modus aequans
          (Comparable.comparison.strict.transposition.specification
            (earliest &i1)
            (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ipso (conjoin &first, (disjoin _, &g2)).
      * intro h.
        quod idem est.
Qed.

(* lt.falsity.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (lt i1 i2 = Kleene3.false
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> c2 <= c1).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro f.
    match (modus aequans (reflection &i1 &i2), &f) with | _ second end.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | lower _ end.
    match &k2 with | _ upper end.
    ipso
      (Comparable.order.transitivity
        _ _ _
        &upper
        (Comparable.order.transitivity _ _ _ &second &lower)).
  - intro all.
    lemma k1 : Completion i1 (earliest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i1)), &w1).
    }
    lemma k2 : Completion i2 (latest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin &w2, (Comparable.order.reflexivity (latest &i2))).
    }
    let proof second := &all _ _ &k1 &k2.
    ipso
      (modus aequans
        (reflection &i1 &i2),
        (conjoin
          (Comparable.order.transitivity
            _ _ _
            &w2
            (Comparable.order.transitivity _ _ _ &second &w1)),
          &second)).
Qed.

(* Falsity needs valid instants at the narrow end: for a pair with the
 * earliest after the latest, the test for [Kleene3.true] can succeed again.
 *)
(* lt.falsity.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      is_valid j1 = true ->
      is_valid j2 = true ->
      i1 [= j1 ->
      i2 [= j2 ->
      lt i1 i2 = Kleene3.false ->
      lt j1 j2 = Kleene3.false.
Proof.
  intros i1 i2 j1 j2 v1 v2 r1 r2 f.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &j1) (latest &j1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &j2) (latest &j2)), &v2.
  simpl Refines in &r1, &r2.
  match &r1 with | lower _ end.
  match &r2 with | _ upper end.
  match (modus aequans (reflection &i1 &i2), &f) with | _ second end.
  let proof s :=
    Comparable.order.transitivity
      _ _ _
      &upper
      (Comparable.order.transitivity _ _ _ &second &lower).
  ipso
    (modus aequans
      (reflection &j1 &j2),
      (conjoin
        (Comparable.order.transitivity
          _ _ _
          &w2
          (Comparable.order.transitivity _ _ _ &s &w1)),
        &s)).
Qed.

(* lt.falsity.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      lt i1 i2 = Kleene3.false -> Completion i1 c1 -> Completion i2 c2 -> ~ (c1 < c2).
Proof.
  intros i1 i2 c1 c2 f k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &f.
  simpl (~ _) in |- *.
  intro h.
  ipso
    (Comparable.order.strict.irreflexivity
      _
      (Comparable.order.mixed.left.transitivity (&all &c1 &c2 &k1 &k2) &h)).
Qed.

End falsity. (* lt.falsity *)

(* Between two determinate instants the result is never [Kleene3.unknown]. *)
(* lt.determinate *)
Theorem determinate
  : forall (c1 : Chronon) (c2 : Chronon) .
      lt (Instant.determinate c1) (Instant.determinate c2)
      = Kleene3.from_bool (Comparable.lt Chronon.compare c1 c2).
Proof.
  intros c1 c2.
  simpl lt, Instant.determinate, earliest, latest, Comparable.lt in |- *.
  match (Chronon.compare &c1 &c2) with | | | end; simpl in |- *; quod idem est.
Qed.

End lt. (* lt *)

Module le. (* le *)

Module truth. (* le.truth *)

(* le.truth.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      le i1 i2 = Kleene3.true <-> latest i1 <= earliest i2.
Proof.
  intros i1 i2.
  simpl le in |- *.
  match (Chronon.compare (latest &i1) (earliest &i2)) with | | | end |- c.
  - divide et impera.
    + intro e.
      ipso
        (disjoin
          _,
          (modus aequans
            (Comparable.comparison.strict.specification (latest &i1) (earliest &i2)),
            &c)).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ipso
        (disjoin
          (modus aequans
            (Comparable.comparison.equality.specification (latest &i1) (earliest &i2)),
            &c),
          _).
    + intro h.
      quod idem est.
  - divide et impera.
    + match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end; intro e; ex &e quodlibet.
    + intro h.
      let proof g :=
        modus aequans
          (Comparable.comparison.strict.transposition.specification
            (latest &i1)
            (earliest &i2)),
          &c.
      ex
        (Comparable.order.strict.irreflexivity
          _
          (Comparable.order.mixed.left.transitivity &h &g))
        quodlibet.
Qed.

(* le.truth.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (le i1 i2 = Kleene3.true
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> c1 <= c2).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro t.
    let proof h := modus aequans (reflection &i1 &i2), &t.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | _ upper end.
    match &k2 with | lower _ end.
    ipso
      (Comparable.order.transitivity
        _ _ _
        &upper
        (Comparable.order.transitivity _ _ _ &h &lower)).
  - intro all.
    lemma k1 : Completion i1 (latest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin &w1, (Comparable.order.reflexivity (latest &i1))).
    }
    lemma k2 : Completion i2 (earliest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i2)), &w2).
    }
    ipso (modus aequans (reflection &i1 &i2), (&all _ _ &k1 &k2)).
Qed.

(* le.truth.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      i1 [= j1 ->
      i2 [= j2 ->
      le i1 i2 = Kleene3.true ->
      le j1 j2 = Kleene3.true.
Proof.
  intros i1 i2 j1 j2 r1 r2 t.
  simpl Refines in &r1, &r2.
  match &r1 with | _ upper end.
  match &r2 with | lower _ end.
  let proof h := modus aequans (reflection &i1 &i2), &t.
  ipso
    (modus aequans
      (reflection &j1 &j2),
      (Comparable.order.transitivity
        _ _ _
        &upper
        (Comparable.order.transitivity _ _ _ &h &lower))).
Qed.

(* le.truth.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      le i1 i2 = Kleene3.true -> Completion i1 c1 -> Completion i2 c2 -> c1 <= c2.
Proof.
  intros i1 i2 c1 c2 t k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &t.
  ipso (&all &c1 &c2 &k1 &k2).
Qed.

End truth. (* le.truth *)

Module falsity. (* le.falsity *)

(* The first inequality says that the test for [Kleene3.true] failed. It
 * follows from the second for valid instants, and not otherwise.
 *)
(* le.falsity.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      le i1 i2 = Kleene3.false
      <-> earliest i2 < latest i1 /\ latest i2 < earliest i1.
Proof.
  intros i1 i2.
  simpl le in |- *.
  match (Chronon.compare (latest &i1) (earliest &i2)) with | | | end |- c.
  - let proof s :=
      modus aequans
        (Comparable.comparison.strict.specification (latest &i1) (earliest &i2)),
        &c.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | first _ end.
      ex (Comparable.order.strict.asymmetry _ _ &s &first) quodlibet.
  - let proof e1 :=
      modus aequans
        (Comparable.comparison.equality.specification (latest &i1) (earliest &i2)),
        &c.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | first _ end.
      leibniz &e1 in &first.
      ex (Comparable.order.strict.irreflexivity _ &first) quodlibet.
  - let proof g1 :=
      modus aequans
        (Comparable.comparison.strict.transposition.specification
          (latest &i1)
          (earliest &i2)),
        &c.
    match (Chronon.compare (earliest &i1) (latest &i2)) with | | | end |- d.
    + let proof s :=
        modus aequans
          (Comparable.comparison.strict.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro h.
        match &h with | _ second end.
        ex (Comparable.order.strict.asymmetry _ _ &s &second) quodlibet.
    + let proof e2 :=
        modus aequans
          (Comparable.comparison.equality.specification (earliest &i1) (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro h.
        match &h with | _ second end.
        leibniz &e2 in &second.
        ex (Comparable.order.strict.irreflexivity _ &second) quodlibet.
    + let proof g2 :=
        modus aequans
          (Comparable.comparison.strict.transposition.specification
            (earliest &i1)
            (latest &i2)),
          &d.
      divide et impera.
      * intro e.
        ipso (conjoin &g1, &g2).
      * intro h.
        quod idem est.
Qed.

(* le.falsity.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (le i1 i2 = Kleene3.false
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> c2 < c1).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro f.
    match (modus aequans (reflection &i1 &i2), &f) with | _ second end.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | lower _ end.
    match &k2 with | _ upper end.
    ipso
      (Comparable.order.mixed.right.transitivity
        (Comparable.order.mixed.left.transitivity &upper &second)
        &lower).
  - intro all.
    lemma k1 : Completion i1 (earliest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i1)), &w1).
    }
    lemma k2 : Completion i2 (latest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin &w2, (Comparable.order.reflexivity (latest &i2))).
    }
    let proof second := &all _ _ &k1 &k2.
    ipso
      (modus aequans
        (reflection &i1 &i2),
        (conjoin
          (Comparable.order.mixed.right.transitivity
            (Comparable.order.mixed.left.transitivity &w2 &second)
            &w1),
          &second)).
Qed.

(* le.falsity.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      is_valid j1 = true ->
      is_valid j2 = true ->
      i1 [= j1 ->
      i2 [= j2 ->
      le i1 i2 = Kleene3.false ->
      le j1 j2 = Kleene3.false.
Proof.
  intros i1 i2 j1 j2 v1 v2 r1 r2 f.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &j1) (latest &j1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &j2) (latest &j2)), &v2.
  simpl Refines in &r1, &r2.
  match &r1 with | lower _ end.
  match &r2 with | _ upper end.
  match (modus aequans (reflection &i1 &i2), &f) with | _ second end.
  let proof s :=
    Comparable.order.mixed.right.transitivity
      (Comparable.order.mixed.left.transitivity &upper &second)
      &lower.
  ipso
    (modus aequans
      (reflection &j1 &j2),
      (conjoin
        (Comparable.order.mixed.right.transitivity
          (Comparable.order.mixed.left.transitivity &w2 &s)
          &w1),
        &s)).
Qed.

(* le.falsity.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      le i1 i2 = Kleene3.false -> Completion i1 c1 -> Completion i2 c2 -> ~ (c1 <= c2).
Proof.
  intros i1 i2 c1 c2 f k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &f.
  simpl (~ _) in |- *.
  intro h.
  ipso
    (Comparable.order.strict.irreflexivity
      _
      (Comparable.order.mixed.left.transitivity &h (&all &c1 &c2 &k1 &k2))).
Qed.

End falsity. (* le.falsity *)

(* le.determinate *)
Theorem determinate
  : forall (c1 : Chronon) (c2 : Chronon) .
      le (Instant.determinate c1) (Instant.determinate c2)
      = Kleene3.from_bool (Comparable.le Chronon.compare c1 c2).
Proof.
  intros c1 c2.
  simpl le, Instant.determinate, earliest, latest, Comparable.le in |- *.
  match (Chronon.compare &c1 &c2) with | | | end; simpl in |- *; quod idem est.
Qed.

End le. (* le *)

Module eq. (* eq *)

Module truth. (* eq.truth *)

(* eq.truth.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      eq i1 i2 = Kleene3.true
      <-> latest i1 <= earliest i2 /\ latest i2 <= earliest i1.
Proof.
  intros i1 i2.
  simpl eq in |- *.
  divide et impera.
  - intro e.
    let proof both :=
      modus aequans
        (Kleene3.conjunction.truth.specification (le &i1 &i2) (le &i2 &i1)),
        &e.
    match &both with | t1 t2 end.
    ipso
      (conjoin
        (modus aequans (le.truth.reflection &i1 &i2), &t1),
        (modus aequans (le.truth.reflection &i2 &i1), &t2)).
  - intro h.
    match &h with | a b end.
    ipso
      (modus aequans
        (Kleene3.conjunction.truth.specification (le &i1 &i2) (le &i2 &i1)),
        (conjoin
          (modus aequans (le.truth.reflection &i1 &i2), &a),
          (modus aequans (le.truth.reflection &i2 &i1), &b))).
Qed.

(* eq.truth.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (eq i1 i2 = Kleene3.true
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> c1 = c2).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro t.
    match (modus aequans (reflection &i1 &i2), &t) with | a b end.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | lower1 upper1 end.
    match &k2 with | lower2 upper2 end.
    ipso
      (Comparable.order.antisymmetry
        &c1
        &c2
        (Comparable.order.transitivity
          _ _ _
          &upper1
          (Comparable.order.transitivity _ _ _ &a &lower2))
        (Comparable.order.transitivity
          _ _ _
          &upper2
          (Comparable.order.transitivity _ _ _ &b &lower1))).
  - intro all.
    lemma k1e : Completion i1 (earliest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i1)), &w1).
    }
    lemma k1l : Completion i1 (latest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin &w1, (Comparable.order.reflexivity (latest &i1))).
    }
    lemma k2e : Completion i2 (earliest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i2)), &w2).
    }
    lemma k2l : Completion i2 (latest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin &w2, (Comparable.order.reflexivity (latest &i2))).
    }
    lemma a : latest i1 <= earliest i2.
    {
      ipso (disjoin (&all _ _ &k1l &k2e), _).
    }
    lemma b : latest i2 <= earliest i1.
    {
      ipso (disjoin (symm (&all _ _ &k1e &k2l)), _).
    }
    ipso (modus aequans (reflection &i1 &i2), (conjoin &a, &b)).
Qed.

(* eq.truth.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      i1 [= j1 ->
      i2 [= j2 ->
      eq i1 i2 = Kleene3.true ->
      eq j1 j2 = Kleene3.true.
Proof.
  intros i1 i2 j1 j2 r1 r2 t.
  simpl Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  match (modus aequans (reflection &i1 &i2), &t) with | a b end.
  ipso
    (modus aequans
      (reflection &j1 &j2),
      (conjoin
        (Comparable.order.transitivity
          _ _ _
          &upper1
          (Comparable.order.transitivity _ _ _ &a &lower2)),
        (Comparable.order.transitivity
          _ _ _
          &upper2
          (Comparable.order.transitivity _ _ _ &b &lower1)))).
Qed.

(* eq.truth.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      eq i1 i2 = Kleene3.true -> Completion i1 c1 -> Completion i2 c2 -> c1 = c2.
Proof.
  intros i1 i2 c1 c2 t k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &t.
  ipso (&all &c1 &c2 &k1 &k2).
Qed.

End truth. (* eq.truth *)

Module falsity. (* eq.falsity *)

(* One range lies wholly after the other. *)
(* eq.falsity.reflection *)
Theorem reflection
  : forall (i1 : Instant) (i2 : Instant) .
      eq i1 i2 = Kleene3.false
      <-> (earliest i2 < latest i1 /\ latest i2 < earliest i1)
          \/ (earliest i1 < latest i2 /\ latest i1 < earliest i2).
Proof.
  intros i1 i2.
  simpl eq in |- *.
  divide et impera.
  - intro e.
    let proof either :=
      modus aequans
        (Kleene3.conjunction.falsity.specification (le &i1 &i2) (le &i2 &i1)),
        &e.
    match &either with | f1 | f2 end.
    + ipso (disjoin (modus aequans (le.falsity.reflection &i1 &i2), &f1), _).
    + ipso (disjoin _, (modus aequans (le.falsity.reflection &i2 &i1), &f2)).
  - intro h.
    match &h with | after | before end.
    + ipso
        (modus aequans
          (Kleene3.conjunction.falsity.specification (le &i1 &i2) (le &i2 &i1)),
          (disjoin (modus aequans (le.falsity.reflection &i1 &i2), &after), _)).
    + ipso
        (modus aequans
          (Kleene3.conjunction.falsity.specification (le &i1 &i2) (le &i2 &i1)),
          (disjoin _, (modus aequans (le.falsity.reflection &i2 &i1), &before))).
Qed.

(* Two valid ranges that share no chronon lie one wholly after the other;
 * otherwise the later of the two earliest chronons is in both.
 *)
(* eq.falsity.specification *)
Theorem specification
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid i1 = true ->
      is_valid i2 = true ->
      (eq i1 i2 = Kleene3.false
        <-> forall (c1 : Chronon) (c2 : Chronon) .
              Completion i1 c1 -> Completion i2 c2 -> ~ (c1 = c2)).
Proof.
  intros i1 i2 v1 v2.
  simpl is_valid in &v1, &v2.
  let proof w1 :=
    modus aequans (Comparable.order.reflection (earliest &i1) (latest &i1)), &v1.
  let proof w2 :=
    modus aequans (Comparable.order.reflection (earliest &i2) (latest &i2)), &v2.
  divide et impera.
  - intro f.
    intros c1 c2 k1 k2.
    simpl Completion in &k1, &k2.
    match &k1 with | lower1 upper1 end.
    match &k2 with | lower2 upper2 end.
    simpl (~ _) in |- *.
    intro e.
    match (modus aequans (reflection &i1 &i2), &f) with | after | before end.
    + match &after with | _ second end.
      let proof s :=
        Comparable.order.mixed.right.transitivity
          (Comparable.order.mixed.left.transitivity &upper2 &second)
          &lower1.
      leibniz &e in &s.
      ipso (Comparable.order.strict.irreflexivity _ &s).
    + match &before with | _ second end.
      let proof s :=
        Comparable.order.mixed.right.transitivity
          (Comparable.order.mixed.left.transitivity &upper1 &second)
          &lower2.
      leibniz &e in &s.
      ipso (Comparable.order.strict.irreflexivity _ &s).
  - intro all.
    lemma k1e : Completion i1 (earliest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i1)), &w1).
    }
    lemma k1l : Completion i1 (latest i1).
    {
      simpl Completion in |- *.
      ipso (conjoin &w1, (Comparable.order.reflexivity (latest &i1))).
    }
    lemma k2e : Completion i2 (earliest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin (Comparable.order.reflexivity (earliest &i2)), &w2).
    }
    lemma k2l : Completion i2 (latest i2).
    {
      simpl Completion in |- *.
      ipso (conjoin &w2, (Comparable.order.reflexivity (latest &i2))).
    }
    lemma apart
      : (earliest i2 < latest i1 /\ latest i2 < earliest i1)
        \/ (earliest i1 < latest i2 /\ latest i1 < earliest i2).
    {
      match (Comparable.order.strict.trichotomy (latest &i2) (earliest &i1)) with
      | s
      | rest
      end.
      - ipso
          (disjoin
            (conjoin
              (Comparable.order.mixed.right.transitivity
                (Comparable.order.mixed.left.transitivity &w2 &s)
                &w1),
              &s),
            _).
      - match &rest with | e | s end.
        + ex (&all _ _ &k1e &k2l (symm &e)) quodlibet.
        + match (Comparable.order.strict.trichotomy (latest &i1) (earliest &i2)) with
          | t
          | rest'
          end.
          * ipso (disjoin _, (conjoin &s, &t)).
          * match &rest' with | e | t end.
            -- ex (&all _ _ &k1l &k2e &e) quodlibet.
            -- match (Comparable.order.totality (earliest &i1) (earliest &i2)) with
               | p
               | p
               end.
               ++ lemma k : Completion i1 (earliest i2).
                  {
                    simpl Completion in |- *.
                    ipso (conjoin &p, (disjoin _, &t)).
                  }
                  ex (&all _ _ &k &k2e (refl (earliest &i2))) quodlibet.
               ++ lemma k : Completion i2 (earliest i1).
                  {
                    simpl Completion in |- *.
                    ipso (conjoin &p, (disjoin _, &s)).
                  }
                  ex (&all _ _ &k1e &k (refl (earliest &i1))) quodlibet.
    }
    ipso (modus aequans (reflection &i1 &i2), &apart).
Qed.

(* eq.falsity.monotonicity *)
Theorem monotonicity
  : forall {i1 : Instant} {i2 : Instant} {j1 : Instant} {j2 : Instant} .
      is_valid j1 = true ->
      is_valid j2 = true ->
      i1 [= j1 ->
      i2 [= j2 ->
      eq i1 i2 = Kleene3.false ->
      eq j1 j2 = Kleene3.false.
Proof.
  intros i1 i2 j1 j2 v1 v2 r1 r2 f.
  match (modus aequans (reflection &i1 &i2), &f) with | after | before end.
  - let proof f1 := modus aequans (le.falsity.reflection &i1 &i2), &after.
    let proof g1 := le.falsity.monotonicity &v1 &v2 &r1 &r2 &f1.
    ipso
      (modus aequans
        (reflection &j1 &j2),
        (disjoin (modus aequans (le.falsity.reflection &j1 &j2), &g1), _)).
  - let proof f2 := modus aequans (le.falsity.reflection &i2 &i1), &before.
    let proof g2 := le.falsity.monotonicity &v2 &v1 &r2 &r1 &f2.
    ipso
      (modus aequans
        (reflection &j1 &j2),
        (disjoin _, (modus aequans (le.falsity.reflection &j2 &j1), &g2))).
Qed.

(* eq.falsity.soundness *)
Theorem soundness
  : forall (i1 : Instant) (i2 : Instant) (c1 : Chronon) (c2 : Chronon) .
      eq i1 i2 = Kleene3.false -> Completion i1 c1 -> Completion i2 c2 -> ~ (c1 = c2).
Proof.
  intros i1 i2 c1 c2 f k1 k2.
  let proof all :=
    modus aequans
      (specification
        &i1
        &i2
        (completion.validity &i1 &c1 &k1)
        (completion.validity &i2 &c2 &k2)),
      &f.
  ipso (&all &c1 &c2 &k1 &k2).
Qed.

End falsity. (* eq.falsity *)

(* eq.determinate *)
Theorem determinate
  : forall (c1 : Chronon) (c2 : Chronon) .
      eq (Instant.determinate c1) (Instant.determinate c2)
      = Kleene3.from_bool (Comparable.eq Chronon.compare c1 c2).
Proof.
  intros c1 c2.
  simpl eq, le, Instant.determinate, earliest, latest, Comparable.eq in |- *.
  leibniz (Chronon.comparison.antisymmetry &c2 &c1) in |- *.
  match (Chronon.compare &c1 &c2) with | | | end; simpl in |- *; quod idem est.
Qed.

(* The two comparisons that make [eq] change places, and the conjunction of
 * [Kleene3] does not depend on their order.
 *)
(* eq.symmetry *)
Theorem symmetry : forall (i1 : Instant) (i2 : Instant) . eq i1 i2 = eq i2 i1.
Proof.
  intros i1 i2.
  simpl eq in |- *.
  ipso (Kleene3.conjunction.commutativity (le &i1 &i2) (le &i2 &i1)).
Qed.

End eq. (* eq *)

End Instant. (* Instant *)

Abbreviation Instant := Instant.T.

Export (notations) Instant.
