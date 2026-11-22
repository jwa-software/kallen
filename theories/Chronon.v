(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Machine.Int64.
From JW Require Import Data.Number.Binary.SignedBin.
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

(* The next chronon. An infinity is its own next chronon. The latest finite
 * chronon has none: the step from it answers [None].
 *)
(* [Chronon -> Option Chronon] *)
Definition successor := fun (c : Chronon) .
  match is_finite c with
  | true  => make (value c + Int64.One)
  | false => Some c
  end.

(* The chronon before, with an infinity its own and none before the earliest
 * finite chronon.
 *)
(* [Chronon -> Option Chronon] *)
Definition predecessor := fun (c : Chronon) .
  match is_finite c with
  | true  => make (value c - Int64.One)
  | false => Some c
  end.

(* The next chronon, or [c] itself when it has none. So the latest finite
 * chronon stays where it is, as the two infinities do, and a comparison with
 * the result needs no case for a missing chronon.
 *)
(* [Chronon -> Chronon] *)
Definition saturating_successor := fun (c : Chronon) .
  Option.unwrap_or c (successor c).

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

(* infinity.classification *)
Theorem classification
  : forall (c : Chronon) .
      is_finite c = true \/ c = NegativeInfinity \/ c = PositiveInfinity.
Proof.
  intro c.
  match &c with | introduction v a end.
  match (modus aequans (Assert.disjunction _ _), &a) with | rest | above end.
  - match (modus aequans (Assert.disjunction _ _), &rest) with | finite | below end.
    + lemma computed : is_finite_value v = true.
      {
        ipso (modus aequans (Assert.specification _), &finite).
      }
      ipso (disjoin &computed, _).
    + let proof e :=
        modus aequans
          (Comparable.comparison.equality.reflection &v negative_infinity_value),
          (modus aequans (Assert.specification _), &below).
      ipso
        (disjoin
          _,
          (disjoin
            (extensionality (Chronon.introduction &v &a) NegativeInfinity &e),
            _)).
  - let proof e :=
      modus aequans
        (Comparable.comparison.equality.reflection &v positive_infinity_value),
        (modus aequans (Assert.specification _), &above).
    ipso
      (disjoin
        _,
        (disjoin
          _,
          (extensionality (Chronon.introduction &v &a) PositiveInfinity &e))).
Qed.

End infinity. (* infinity *)

Module finiteness. (* finiteness *)

(* A finite chronon is far from both ends of an [Int64], so one step from it
 * does not wrap.
 *)
(* finiteness.interior *)
Theorem interior
  : forall (c : Chronon) .
      is_finite c = true -> ~ (value c = Int64.Max) /\ ~ (value c = Int64.Min).
Proof.
  intros c finite.
  match (bound.range &c &finite) with | lower upper end.
  divide et impera.
  - simpl (~ _) in |- *.
    intro e.
    lemma inside : max_value < Int64.Max.
    {
      lemma computed : Int64.compare max_value Int64.Max = Comparison.Lt.
      {
        ipso (Identity.reflexivity _).
      }
      ipso
        (modus aequans
          (Comparable.comparison.strict.specification max_value Int64.Max),
          &computed).
    }
    lemma high : Comparable.LessOrEqual Int64.LessThan (value c) max_value.
    {
      match &upper with | same | smaller end.
      - ipso (disjoin (congru value, &same), _).
      - ipso (disjoin _, &smaller).
    }
    leibniz &e in &high.
    ipso
      (Comparable.order.strict.irreflexivity
        _
        (Comparable.order.mixed.left.transitivity &high &inside)).
  - simpl (~ _) in |- *.
    intro e.
    lemma inside : Int64.Min < min_value.
    {
      lemma computed : Int64.compare Int64.Min min_value = Comparison.Lt.
      {
        ipso (Identity.reflexivity _).
      }
      ipso
        (modus aequans
          (Comparable.comparison.strict.specification Int64.Min min_value),
          &computed).
    }
    lemma low : Comparable.LessOrEqual Int64.LessThan min_value (value c).
    {
      match &lower with | same | smaller end.
      - ipso (disjoin (congru value, &same), _).
      - ipso (disjoin _, &smaller).
    }
    leibniz &e in &low.
    ipso
      (Comparable.order.strict.irreflexivity
        _
        (Comparable.order.mixed.right.transitivity &inside &low)).
Qed.

End finiteness. (* finiteness *)

Module succession. (* succession *)

(* succession.evaluation *)
Theorem evaluation
  : forall (c : Chronon) (c' : Chronon) .
      is_finite c = true -> successor c = Some c' -> value c' = value c + Int64.One.
Proof.
  intros c c' finite.
  simpl successor in |- *.
  leibniz &finite in |- *.
  intro e.
  match (Assert.guarding.inversion _ _ _ &e) with | a same end.
  leibniz <- &same in |- *.
  simpl value in |- *.
  quod idem est.
Qed.

(* succession.order *)
Theorem order
  : forall (c : Chronon) (c' : Chronon) .
      is_finite c = true -> successor c = Some c' -> (c < c')%chronon.
Proof.
  intros c c' finite e.
  simpl LessThan in |- *.
  leibniz (evaluation &c &c' &finite &e) in |- *.
  match (finiteness.interior &c &finite) with | not_max _ end.
  ipso (Int64.increment.extensivity (value &c) &not_max).
Qed.

(* No chronon lies between a finite chronon and the next. *)
(* succession.adjacency *)
Theorem adjacency
  : forall (c : Chronon) (c' : Chronon) (x : Chronon) .
      is_finite c = true ->
      successor c = Some c' ->
      ~ ((c < x)%chronon /\ (x < c')%chronon).
Proof.
  intros c c' x finite e.
  simpl (~ _) in |- *.
  intro both.
  match &both with | above below end.
  simpl LessThan in &above, &below.
  leibniz (evaluation &c &c' &finite &e) in &below.
  match (finiteness.interior &c &finite) with | not_max _ end.
  lemma a : (Int64.to_b_signed (value c) < Int64.to_b_signed (value x))%b_signed.
  {
    ipso
      (modus aequans
        (Int64.Width.order.strict.specification (value &c) (value &x)),
        &above).
  }
  lemma b
    : (Int64.to_b_signed (value x)
       < Int64.to_b_signed (value c + Int64.One))%b_signed.
  {
    ipso
      (modus aequans
        (Int64.Width.order.strict.specification (value &x) (value &c + Int64.One)),
        &below).
  }
  leibniz (Int64.increment.exactness (value &c) &not_max) in &b.
  ipso (SignedBin.order.increment.adjacency _ _ (conjoin &a, &b)).
Qed.

(* An infinity stays where it is and is still the least or the greatest, so
 * only two finite chronons need the arithmetic.
 *)
(* succession.monotonicity *)
Theorem monotonicity
  : forall (c1 : Chronon) (c2 : Chronon) (c1' : Chronon) (c2' : Chronon) .
      (c1 <= c2)%chronon ->
      successor c1 = Some c1' ->
      successor c2 = Some c2' ->
      (c1' <= c2')%chronon.
Proof.
  intros c1 c2 c1' c2' h e1 e2.
  match (infinity.classification &c1) with | finite1 | infinite1 end.
  - match (infinity.classification &c2) with | finite2 | infinite2 end.
    + match &h with | same | smaller end.
      * leibniz &same in &e1.
        leibniz &e1 in &e2.
        ipso (disjoin (Option.some.injectivity &e2), _).
      * simpl LessThan in &smaller.
        match (finiteness.interior &c1 &finite1) with | not_max1 _ end.
        match (finiteness.interior &c2 &finite2) with | not_max2 _ end.
        lemma s
          : (Int64.to_b_signed (value c1) < Int64.to_b_signed (value c2))%b_signed.
        {
          ipso
            (modus aequans
              (Int64.Width.order.strict.specification (value &c1) (value &c2)),
              &smaller).
        }
        let proof moved :=
          SignedBin.addition.order.strict.monotonicity 1%b_signed _ _ &s.
        leibniz
          (SignedBin.addition.commutativity 1%b_signed (Int64.to_b_signed (value &c1))),
          (SignedBin.addition.commutativity 1%b_signed (Int64.to_b_signed (value &c2)))
          in &moved.
        leibniz <- (Int64.increment.exactness (value &c1) &not_max1) in &moved.
        leibniz <- (Int64.increment.exactness (value &c2) &not_max2) in &moved.
        lemma stepped : value c1' < value c2'.
        {
          leibniz
            (evaluation &c1 &c1' &finite1 &e1),
            (evaluation &c2 &c2' &finite2 &e2)
            in |- *.
          ipso
            (modus aequans
              (Int64.Width.order.strict.specification
                (value &c1 + Int64.One)
                (value &c2 + Int64.One)),
              &moved).
        }
        ipso (disjoin _, &stepped).
    + match &infinite2 with | low | high end.
      * leibniz &low in &h.
        let proof e :=
          Comparable.order.antisymmetry _ _ &h (infinity.negative.minimum &c1).
        leibniz &e in &e1.
        lemma fixed : c1' = NegativeInfinity.
        {
          ipso (symm (Option.some.injectivity &e1)).
        }
        leibniz &fixed in |- *.
        ipso (infinity.negative.minimum &c2').
      * leibniz &high in &e2.
        lemma fixed : c2' = PositiveInfinity.
        {
          ipso (symm (Option.some.injectivity &e2)).
        }
        leibniz &fixed in |- *.
        ipso (infinity.positive.maximum &c1').
  - match &infinite1 with | low | high end.
    + leibniz &low in &e1.
      lemma fixed : c1' = NegativeInfinity.
      {
        ipso (symm (Option.some.injectivity &e1)).
      }
      leibniz &fixed in |- *.
      ipso (infinity.negative.minimum &c2').
    + leibniz &high in &h.
      let proof e :=
        Comparable.order.antisymmetry _ _ (infinity.positive.maximum &c2) &h.
      leibniz &e in &e2.
      lemma fixed : c2' = PositiveInfinity.
      {
        ipso (symm (Option.some.injectivity &e2)).
      }
      leibniz &fixed in |- *.
      ipso (infinity.positive.maximum &c1').
Qed.

Module saturating. (* succession.saturating *)

(* succession.saturating.extensivity *)
Theorem extensivity : forall (c : Chronon) . (c <= saturating_successor c)%chronon.
Proof.
  intro c.
  simpl saturating_successor in |- *.
  match (successor &c) with | None | Some c' end |- e.
  - simpl Option.unwrap_or in |- *.
    ipso (Comparable.order.reflexivity &c).
  - simpl Option.unwrap_or in |- *.
    match (infinity.classification &c) with | finite | infinite end.
    + ipso (disjoin _, (succession.order &c &c' &finite &e)).
    + match &infinite with | low | high end.
      * leibniz &low in |- *.
        ipso (infinity.negative.minimum &c').
      * leibniz &high in &e |- *.
        ipso (disjoin (Option.some.injectivity &e), _).
Qed.

(* The step from [c1] does not pass a chronon after [c1]: it reaches the
 * next one, or it stays.
 *)
(* succession.saturating.adjacency *)
Theorem adjacency
  : forall (c1 : Chronon) (c2 : Chronon) .
      (c1 < c2)%chronon -> (saturating_successor c1 <= c2)%chronon.
Proof.
  intros c1 c2 h.
  simpl saturating_successor in |- *.
  match (successor &c1) with | None | Some c1' end |- e.
  - simpl Option.unwrap_or in |- *.
    ipso (disjoin _, &h).
  - simpl Option.unwrap_or in |- *.
    match (infinity.classification &c1) with | finite | infinite end.
    + match (Comparable.order.totality &c1' &c2) with | forward | backward end.
      * ipso &forward.
      * match &backward with | same | smaller end.
        { ipso (disjoin (symm &same), _). }
        {
          ex
            (succession.adjacency &c1 &c1' &c2 &finite &e (conjoin &h, &smaller))
            quodlibet.
        }
    + match &infinite with | low | high end.
      * leibniz &low in &e.
        lemma fixed : c1' = NegativeInfinity.
        {
          ipso (symm (Option.some.injectivity &e)).
        }
        leibniz &fixed in |- *.
        ipso (infinity.negative.minimum &c2).
      * leibniz &high in &h.
        ex
          (Comparable.order.strict.irreflexivity
            _
            (Comparable.order.mixed.right.transitivity
              &h
              (infinity.positive.maximum &c2)))
          quodlibet.
Qed.

(* succession.saturating.monotonicity *)
Theorem monotonicity
  : forall (c1 : Chronon) (c2 : Chronon) .
      (c1 <= c2)%chronon ->
      (saturating_successor c1 <= saturating_successor c2)%chronon.
Proof.
  intros c1 c2 h.
  match &h with | same | smaller end.
  - leibniz &same in |- *.
    ipso (Comparable.order.reflexivity (saturating_successor &c2)).
  - ipso
      (Comparable.order.transitivity
        _ _ _
        (adjacency &c1 &c2 &smaller)
        (extensivity &c2)).
Qed.

End saturating. (* succession.saturating *)

End succession. (* succession *)

Module precession. (* precession *)

(* precession.evaluation *)
Theorem evaluation
  : forall (c : Chronon) (c' : Chronon) .
      is_finite c = true -> predecessor c = Some c' -> value c' = value c - Int64.One.
Proof.
  intros c c' finite.
  simpl predecessor in |- *.
  leibniz &finite in |- *.
  intro e.
  match (Assert.guarding.inversion _ _ _ &e) with | a same end.
  leibniz <- &same in |- *.
  simpl value in |- *.
  quod idem est.
Qed.

(* precession.order *)
Theorem order
  : forall (c : Chronon) (c' : Chronon) .
      is_finite c = true -> predecessor c = Some c' -> (c' < c)%chronon.
Proof.
  intros c c' finite e.
  simpl LessThan in |- *.
  leibniz (evaluation &c &c' &finite &e) in |- *.
  match (finiteness.interior &c &finite) with | _ not_min end.
  ipso (Int64.decrement.extensivity (value &c) &not_min).
Qed.

(* precession.adjacency *)
Theorem adjacency
  : forall (c : Chronon) (c' : Chronon) (x : Chronon) .
      is_finite c = true ->
      predecessor c = Some c' ->
      ~ ((c' < x)%chronon /\ (x < c)%chronon).
Proof.
  intros c c' x finite e.
  simpl (~ _) in |- *.
  intro both.
  match &both with | above below end.
  simpl LessThan in &above, &below.
  leibniz (evaluation &c &c' &finite &e) in &above.
  match (finiteness.interior &c &finite) with | _ not_min end.
  lemma a
    : (Int64.to_b_signed (value c - Int64.One)
       < Int64.to_b_signed (value x))%b_signed.
  {
    ipso
      (modus aequans
        (Int64.Width.order.strict.specification (value &c - Int64.One) (value &x)),
        &above).
  }
  lemma b : (Int64.to_b_signed (value x) < Int64.to_b_signed (value c))%b_signed.
  {
    ipso
      (modus aequans
        (Int64.Width.order.strict.specification (value &x) (value &c)),
        &below).
  }
  leibniz (Int64.decrement.exactness (value &c) &not_min) in &a.
  leibniz
    <- (SignedBin.addition.inversion.subtraction
         (Int64.to_b_signed (value &c))
         1%b_signed)
    in &b.
  ipso (SignedBin.order.increment.adjacency _ _ (conjoin &a, &b)).
Qed.

(* precession.monotonicity *)
Theorem monotonicity
  : forall (c1 : Chronon) (c2 : Chronon) (c1' : Chronon) (c2' : Chronon) .
      (c1 <= c2)%chronon ->
      predecessor c1 = Some c1' ->
      predecessor c2 = Some c2' ->
      (c1' <= c2')%chronon.
Proof.
  intros c1 c2 c1' c2' h e1 e2.
  match (infinity.classification &c1) with | finite1 | infinite1 end.
  - match (infinity.classification &c2) with | finite2 | infinite2 end.
    + match &h with | same | smaller end.
      * leibniz &same in &e1.
        leibniz &e1 in &e2.
        ipso (disjoin (Option.some.injectivity &e2), _).
      * simpl LessThan in &smaller.
        match (finiteness.interior &c1 &finite1) with | _ not_min1 end.
        match (finiteness.interior &c2 &finite2) with | _ not_min2 end.
        lemma s
          : (Int64.to_b_signed (value c1) < Int64.to_b_signed (value c2))%b_signed.
        {
          ipso
            (modus aequans
              (Int64.Width.order.strict.specification (value &c1) (value &c2)),
              &smaller).
        }
        let proof moved :=
          SignedBin.order.subtraction.left.monotonicity 1%b_signed _ _ &s.
        leibniz <- (Int64.decrement.exactness (value &c1) &not_min1) in &moved.
        leibniz <- (Int64.decrement.exactness (value &c2) &not_min2) in &moved.
        lemma stepped : value c1' < value c2'.
        {
          leibniz
            (evaluation &c1 &c1' &finite1 &e1),
            (evaluation &c2 &c2' &finite2 &e2)
            in |- *.
          ipso
            (modus aequans
              (Int64.Width.order.strict.specification
                (value &c1 - Int64.One)
                (value &c2 - Int64.One)),
              &moved).
        }
        ipso (disjoin _, &stepped).
    + match &infinite2 with | low | high end.
      * leibniz &low in &h.
        let proof e :=
          Comparable.order.antisymmetry _ _ &h (infinity.negative.minimum &c1).
        leibniz &e in &e1.
        lemma fixed : c1' = NegativeInfinity.
        {
          ipso (symm (Option.some.injectivity &e1)).
        }
        leibniz &fixed in |- *.
        ipso (infinity.negative.minimum &c2').
      * leibniz &high in &e2.
        lemma fixed : c2' = PositiveInfinity.
        {
          ipso (symm (Option.some.injectivity &e2)).
        }
        leibniz &fixed in |- *.
        ipso (infinity.positive.maximum &c1').
  - match &infinite1 with | low | high end.
    + leibniz &low in &e1.
      lemma fixed : c1' = NegativeInfinity.
      {
        ipso (symm (Option.some.injectivity &e1)).
      }
      leibniz &fixed in |- *.
      ipso (infinity.negative.minimum &c2').
    + leibniz &high in &h.
      let proof e :=
        Comparable.order.antisymmetry _ _ (infinity.positive.maximum &c2) &h.
      leibniz &e in &e2.
      lemma fixed : c2' = PositiveInfinity.
      {
        ipso (symm (Option.some.injectivity &e2)).
      }
      leibniz &fixed in |- *.
      ipso (infinity.positive.maximum &c1').
Qed.

End precession. (* precession *)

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
