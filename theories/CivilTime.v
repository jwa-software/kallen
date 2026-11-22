(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Calendar.Gregorian.Date.
From JW Require Import Data.Calendar.Month.
From JW Require Import Data.Comparable.
From JW Require Import Data.Machine.Int64.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Number.Binary.SignedBin.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From KAllen Require Import Chronon.
From KAllen Require Import Time.

(* A civil time is what a calendar and a clock show in one place: a date, a
 * time of day, and the offset of that place from UTC. It names exactly one
 * chronon. For example, 01:00:00 on 2000-01-01 at an offset of 60 minutes is
 * midnight at UTC, which is chronon 0; the same date and time at an offset of
 * 0 is one hour later, chronon 3600000000.
 *)
Module CivilTime. (* CivilTime *)

Local Open Scope jw_bin0_scope.
Local Open Scope jw_bin_decimal_scope.

(* An offset from UTC, in minutes: the local time is UTC plus the offset. *)
Abbreviation Offset := SignedBin (only parsing).

(* The last year a date may have. *)
(* [Bin] *)
Definition max_year : Bin := 9999.

(* The greatest offset either way, the bound that FHIR gives a time zone. *)
(* [Bin] *)
Definition max_offset_hours : Bin := 14.

(* [Bin] *)
Definition max_offset : Bin := (max_offset_hours * Time.minutes_in_hour)%b.

(* The year and the offset are in range. Every time of day is. *)
(* [Date -> Offset -> Bool] *)
Definition is_valid := fun (d : Date) (o : Offset) .
  ((Comparable.le Bin.compare (Date.year d) max_year
    && Comparable.le SignedBin.compare (SignedBin.Negative max_offset) o)
    && Comparable.le SignedBin.compare o (SignedBin.Positive max_offset))%bool.

(* The date, the time and the offset, with the proof that they are valid.
 * The proof is what keeps the chronon of a civil time finite.
 *)
Inductive T : Type :=
  | introduction
    : forall (d : Date) (t : Time) (o : Offset) . Assert (is_valid d o) -> T.

Abbreviation CivilTime := T.

(* [CivilTime -> Date] *)
Definition date := fun (c : CivilTime) .
  match c with
  | CivilTime.introduction d _ _ _ => d
  end.

(* [CivilTime -> Time] *)
Definition time := fun (c : CivilTime) .
  match c with
  | CivilTime.introduction _ t _ _ => t
  end.

(* [CivilTime -> Offset] *)
Definition offset := fun (c : CivilTime) .
  match c with
  | CivilTime.introduction _ _ o _ => o
  end.

(* [Date -> Time -> Offset -> Option CivilTime] *)
Definition make := fun (d : Date) (t : Time) (o : Offset) .
  Assert.guard (is_valid d o) (CivilTime.introduction d t o).

(* The civil time of chronon 0: midnight of 2000-01-01, at UTC. *)
(* [CivilTime] *)
Definition Origin : CivilTime :=
  CivilTime.introduction
    (Date.introduction 2000 Month.January 1 I)
    Time.Min
    SignedBin.Zero
    I.

(* The microseconds from the start of 0001-01-01 to the time [t] of the date
 * [d], with no offset.
 *)
(* [Date -> Time -> Bin0] *)
Definition microsecond_number := fun (d : Date) (t : Time) .
  Time.microseconds_in_day * Date.day_number d + Time.microsecond_of_day t.

(* The offset is taken away: a clock ahead of UTC shows a later time for the
 * same chronon.
 *)
(* [CivilTime -> SignedBin] *)
Definition microseconds_from_origin := fun (c : CivilTime) .
  ((SignedBin.from_b0 (microsecond_number (date c) (time c))
    - SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))
    - (SignedBin.Positive Time.microseconds_in_minute * offset c))%b_signed.

(* Two proofs of one validity are equal, so a civil time is its three
 * fields.
 *)
(* extensionality *)
Theorem extensionality
  : forall (c1 : CivilTime) (c2 : CivilTime) .
      date c1 = date c2 -> time c1 = time c2 -> offset c1 = offset c2 -> c1 = c2.
Proof.
  intros c1 c2.
  match &c1 with | introduction d1 t1 o1 a1 end.
  match &c2 with | introduction d2 t2 o2 a2 end.
  simpl date, time, offset in |- *.
  intros ed et eo.
  extro &a2.
  match &ed with | end.
  match &et with | end.
  match &eo with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module construction. (* construction *)

(* construction.specification *)
Theorem specification
  : forall (d : Date) (t : Time) (o : Offset) .
      Assert (is_valid d o) <-> forsome (c : CivilTime) . make d t o = Some c.
Proof.
  intros d t o.
  simpl make in |- *.
  divide et impera.
  - intro a.
    exists (CivilTime.introduction &d &t &o &a).
    ipso (Assert.guarding.evaluation _ _ &a).
  - intro h.
    match &h with | c e end.
    match (Assert.guarding.inversion _ _ _ &e) with | a _ end.
    ipso &a.
Qed.

(* construction.inversion *)
Theorem inversion
  : forall (d : Date) (t : Time) (o : Offset) (c : CivilTime) .
      make d t o = Some c -> (date c = d /\ time c = t) /\ offset c = o.
Proof.
  intros d t o c e.
  simpl make in &e.
  match (Assert.guarding.inversion _ _ _ &e) with | a same end.
  leibniz <- &same in |- *.
  simpl date, time, offset in |- *.
  ipso (conjoin (conjoin (refl &d), (refl &t)), (refl &o)).
Qed.

(* construction.reconstruction *)
Theorem reconstruction
  : forall (c : CivilTime) . make (date c) (time c) (offset c) = Some c.
Proof.
  intro c.
  match &c with | introduction d t o a end.
  simpl date, time, offset, make in |- *.
  ipso (Assert.guarding.evaluation _ _ &a).
Qed.

End construction. (* construction *)

Module conversion. (* conversion *)

(* The day number is below the days before the year after the last one, and
 * the time is below one day, so the count from 0001-01-01 is below a closed
 * number; the offset is between two closed numbers. What is left is two
 * comparisons of closed numbers, which compute.
 *)
(* conversion.boundedness *)
Theorem boundedness
  : forall (c : CivilTime) .
      (Int64.to_b_signed Chronon.min_value <= microseconds_from_origin c
        /\ microseconds_from_origin c <= Int64.to_b_signed Chronon.max_value)%b_signed.
Proof.
  intro c.
  match &c with | introduction d t o a end.
  simpl is_valid in &a.
  match (modus aequans (Assert.conjunction _ _), &a) with | rest a_high end.
  match (modus aequans (Assert.conjunction _ _), &rest) with | a_year a_low end.
  let proof year_bound :=
    modus aequans
      (Comparable.order.reflection (Date.year &d) max_year),
      (modus aequans (Assert.specification _), &a_year).
  let proof low :=
    modus aequans
      (Comparable.order.reflection (SignedBin.Negative max_offset) &o),
      (modus aequans (Assert.specification _), &a_low).
  let proof high :=
    modus aequans
      (Comparable.order.reflection &o (SignedBin.Positive max_offset)),
      (modus aequans (Assert.specification _), &a_high).
  lemma days : Date.day_number d < Date.days_before_year (max_year + 1)%b.
  {
    match (Date.number.boundedness &d) with | _ upper end.
    match &year_bound with | same | smaller end.
    - leibniz &same in &upper.
      ipso &upper.
    - match &smaller with | k e end.
      leibniz (Date.year.succession (Date.year &d)) in &upper.
      let proof step := Date.year.monotonicity (Date.year &d) &k.
      leibniz &e in &step.
      lemma last
        : Date.days_before_year max_year <= Date.days_before_year (max_year + 1)%b.
      {
        lemma computed
          : Bin0.le
              (Date.days_before_year max_year)
              (Date.days_before_year (max_year + 1)%b)
            = true.
        {
          ipso (Identity.reflexivity _).
        }
        ipso
          (modus aequans
            (Comparable.order.reflection
              (Date.days_before_year max_year)
              (Date.days_before_year (max_year + 1)%b)),
            &computed).
      }
      ipso
        (Comparable.order.mixed.right.transitivity
          &upper
          (Comparable.order.transitivity _ _ _ &step &last)).
  }
  lemma within : Time.microsecond_of_day t < Time.microseconds_in_day.
  {
    match &t with | introduction n valid end.
    ipso
      (modus aequans
        (Comparable.order.strict.reflection &n Time.microseconds_in_day),
        (modus aequans (Assert.specification _), &valid)).
  }
  lemma local
    : microsecond_number d t
      < Time.microseconds_in_day * Date.days_before_year (max_year + 1)%b.
  {
    simpl microsecond_number in |- *.
    ipso
      (Bin0.order.positional.boundedness
        Time.microseconds_in_day
        (Date.day_number &d)
        (Date.days_before_year (max_year + 1)%b)
        (Time.microsecond_of_day &t)
        &days
        &within).
  }
  lemma top
    : (SignedBin.from_b0 (microsecond_number d t)
       <= SignedBin.from_b0
            (Time.microseconds_in_day
             * Date.days_before_year (max_year + 1)%b)%b0)%b_signed.
  {
    ipso
      (disjoin
        _,
        (modus aequans (SignedBin.order.embedding.preservation _ _), &local)).
  }
  let proof bottom := SignedBin.order.embedding.nonnegativity (microsecond_number &d &t).
  lemma unit : (0 <= SignedBin.Positive Time.microseconds_in_minute)%b_signed.
  {
    ipso (disjoin _, (SignedBin.order.sign.positivity Time.microseconds_in_minute)).
  }
  let proof ahead :=
    SignedBin.order.negation.reversal
      _ _
      (SignedBin.multiplication.left.order.monotonicity
        (SignedBin.Positive Time.microseconds_in_minute)
        &o
        (SignedBin.Positive max_offset)
        &unit
        &high).
  let proof behind :=
    SignedBin.order.negation.reversal
      _ _
      (SignedBin.multiplication.left.order.monotonicity
        (SignedBin.Positive Time.microseconds_in_minute)
        (SignedBin.Negative max_offset)
        &o
        &unit
        &low).
  let proof fixed :=
    Comparable.order.reflexivity
      (SignedBin.negate
        (SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))).
  let proof least :=
    SignedBin.addition.order.accumulation
      _ _ _ _
      (SignedBin.addition.order.accumulation _ _ _ _ &bottom &fixed)
      &ahead.
  let proof greatest :=
    SignedBin.addition.order.accumulation
      _ _ _ _
      (SignedBin.addition.order.accumulation _ _ _ _ &top &fixed)
      &behind.
  divide et impera.
  - lemma floor
      : (Int64.to_b_signed Chronon.min_value
         <= (0 - SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))
            - (SignedBin.Positive Time.microseconds_in_minute
               * SignedBin.Positive max_offset))%b_signed.
    {
      lemma computed
        : Comparable.le
            SignedBin.compare
            (Int64.to_b_signed Chronon.min_value)
            ((0 - SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))
             - (SignedBin.Positive Time.microseconds_in_minute
                * SignedBin.Positive max_offset))%b_signed
          = true.
      {
        ipso (Identity.reflexivity _).
      }
      ipso (modus aequans (Comparable.order.reflection _ _), &computed).
    }
    ipso (Comparable.order.transitivity _ _ _ &floor &least).
  - lemma ceiling
      : ((SignedBin.from_b0
            (Time.microseconds_in_day * Date.days_before_year (max_year + 1)%b)%b0
          - SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))
         - (SignedBin.Positive Time.microseconds_in_minute
            * SignedBin.Negative max_offset)
         <= Int64.to_b_signed Chronon.max_value)%b_signed.
    {
      lemma computed
        : Comparable.le
            SignedBin.compare
            ((SignedBin.from_b0
                (Time.microseconds_in_day * Date.days_before_year (max_year + 1)%b)%b0
              - SignedBin.from_b0 (microsecond_number (date Origin) (time Origin)))
             - (SignedBin.Positive Time.microseconds_in_minute
                * SignedBin.Negative max_offset))%b_signed
            (Int64.to_b_signed Chronon.max_value)
          = true.
      {
        ipso (Identity.reflexivity _).
      }
      ipso (modus aequans (Comparable.order.reflection _ _), &computed).
    }
    ipso (Comparable.order.transitivity _ _ _ &greatest &ceiling).
Qed.

(* The finite chronons lie well inside an [Int64], so the number does not
 * wrap when it is stored in one.
 *)
(* conversion.exactness *)
Theorem exactness
  : forall (c : CivilTime) .
      Int64.to_b_signed (Int64.from_b_signed (microseconds_from_origin c))
      = microseconds_from_origin c.
Proof.
  intro c.
  match (boundedness &c) with | low high end.
  lemma floor
    : (Int64.to_b_signed Int64.Min <= Int64.to_b_signed Chronon.min_value)%b_signed.
  {
    lemma computed
      : Comparable.le
          SignedBin.compare
          (Int64.to_b_signed Int64.Min)
          (Int64.to_b_signed Chronon.min_value)
        = true.
    {
      ipso (Identity.reflexivity _).
    }
    ipso (modus aequans (Comparable.order.reflection _ _), &computed).
  }
  lemma ceiling
    : (Int64.to_b_signed Chronon.max_value <= Int64.to_b_signed Int64.Max)%b_signed.
  {
    lemma computed
      : Comparable.le
          SignedBin.compare
          (Int64.to_b_signed Chronon.max_value)
          (Int64.to_b_signed Int64.Max)
        = true.
    {
      ipso (Identity.reflexivity _).
    }
    ipso (modus aequans (Comparable.order.reflection _ _), &computed).
  }
  ipso
    (Int64.wrapping.retraction
      _
      (conjoin
        (Comparable.order.transitivity _ _ _ &floor &low),
        (Comparable.order.transitivity _ _ _ &high &ceiling))).
Qed.

(* conversion.finiteness *)
Theorem finiteness
  : forall (c : CivilTime) .
      Chronon.is_finite_value (Int64.from_b_signed (microseconds_from_origin c)) = true.
Proof.
  intro c.
  match (boundedness &c) with | low high end.
  leibniz <- (exactness &c) in &low.
  leibniz <- (exactness &c) in &high.
  (* The order of two [Int64] is the order of their values. *)
  lemma lift
    : forall (x : Int64) (y : Int64) .
        (Int64.to_b_signed x <= Int64.to_b_signed y)%b_signed
        -> Comparable.le Int64.compare x y = true.
  {
    intros x y h.
    match &h with | same | smaller end.
    - let proof e := congru Int64.from_b_signed, &same.
      leibniz (Int64.conversion.section &x), (Int64.conversion.section &y) in &e.
      leibniz &e in |- *.
      ipso
        (modus aequans
          (Comparable.order.reflection &y &y),
          (Comparable.order.reflexivity &y)).
    - lemma weak : Comparable.LessOrEqual Int64.LessThan x y.
      {
        ipso
          (disjoin
            _,
            (modus aequans (Int64.Width.order.strict.specification &x &y), &smaller)).
      }
      ipso (modus aequans (Comparable.order.reflection &x &y), &weak).
  }
  simpl Chronon.is_finite_value in |- *.
  leibniz (&lift _ _ &low), (&lift _ _ &high) in |- *.
  simpl Bool.and in |- *.
  quod idem est.
Qed.

(* conversion.validity *)
Theorem validity
  : forall (c : CivilTime) .
      Assert (Chronon.is_valid (Int64.from_b_signed (microseconds_from_origin c))).
Proof.
  intro c.
  lemma valid
    : Chronon.is_valid (Int64.from_b_signed (microseconds_from_origin c)) = true.
  {
    simpl Chronon.is_valid in |- *.
    leibniz (finiteness &c) in |- *.
    simpl Bool.or in |- *.
    quod idem est.
  }
  ipso (modus aequans (Assert.specification _), &valid).
Qed.

End conversion. (* conversion *)

(* The chronon of a civil time. It is total: [conversion.validity] gives the
 * proof that the chronon needs.
 *)
(* [CivilTime -> Chronon] *)
Definition chronon := fun (c : CivilTime) .
  Chronon.introduction
    (Int64.from_b_signed (microseconds_from_origin c))
    (conversion.validity c).

Module chronon. (* chronon *)

(* chronon.exactness *)
Theorem exactness
  : forall (c : CivilTime) .
      Int64.to_b_signed (Chronon.value (CivilTime.chronon c))
      = microseconds_from_origin c.
Proof.
  intro c.
  ipso (conversion.exactness &c).
Qed.

(* chronon.finiteness *)
Theorem finiteness
  : forall (c : CivilTime) . Chronon.is_finite (CivilTime.chronon c) = true.
Proof.
  intro c.
  ipso (conversion.finiteness &c).
Qed.

(* chronon.origin *)
Theorem origin : Chronon.value (CivilTime.chronon Origin) = Int64.Zero.
Proof.
  ipso (Identity.reflexivity _).
Qed.

(* A later day or a later time adds microseconds, and the same offset takes
 * the same number away, so the order of the fields is the order of the
 * chronons.
 *)
(* chronon.monotonicity *)
Theorem monotonicity
  : forall (c1 : CivilTime) (c2 : CivilTime) .
      offset c1 = offset c2 ->
      Date.day_number (date c1) <= Date.day_number (date c2) ->
      (time c1 <= time c2)%time ->
      (CivilTime.chronon c1 <= CivilTime.chronon c2)%chronon.
Proof.
  intros c1 c2 same_offset days times.
  lemma clock
    : Time.microsecond_of_day (time c1) <= Time.microsecond_of_day (time c2).
  {
    match &times with | same | smaller end.
    - leibniz &same in |- *.
      ipso (Comparable.order.reflexivity _).
    - ipso (disjoin _, &smaller).
  }
  lemma local
    : microsecond_number (date c1) (time c1) <= microsecond_number (date c2) (time c2).
  {
    simpl microsecond_number in |- *.
    ipso
      (Bin0.addition.order.accumulation
        _ _ _ _
        (Bin0.multiplication.left.order.monotonicity
          Time.microseconds_in_day _ _ &days)
        &clock).
  }
  lemma embedded
    : (SignedBin.from_b0 (microsecond_number (date c1) (time c1))
       <= SignedBin.from_b0 (microsecond_number (date c2) (time c2)))%b_signed.
  {
    match &local with | same | smaller end.
    - leibniz &same in |- *.
      ipso (Comparable.order.reflexivity _).
    - ipso
        (disjoin
          _,
          (modus aequans (SignedBin.order.embedding.preservation _ _), &smaller)).
  }
  lemma numbers
    : (microseconds_from_origin c1 <= microseconds_from_origin c2)%b_signed.
  {
    simpl microseconds_from_origin in |- *.
    leibniz &same_offset in |- *.
    ipso
      (SignedBin.addition.order.accumulation
        _ _ _ _
        (SignedBin.addition.order.accumulation
          _ _ _ _
          &embedded
          (Comparable.order.reflexivity _))
        (Comparable.order.reflexivity _)).
  }
  leibniz <- (conversion.exactness &c1) in &numbers.
  leibniz <- (conversion.exactness &c2) in &numbers.
  match &numbers with | same | smaller end.
  - let proof e := congru Int64.from_b_signed, &same.
    leibniz
      (Int64.conversion.section (Int64.from_b_signed (microseconds_from_origin &c1))),
      (Int64.conversion.section (Int64.from_b_signed (microseconds_from_origin &c2)))
      in &e.
    ipso
      (disjoin
        (Chronon.extensionality (CivilTime.chronon &c1) (CivilTime.chronon &c2) &e),
        _).
  - ipso
      (disjoin
        _,
        (modus aequans
          (Int64.Width.order.strict.specification
            (Int64.from_b_signed (microseconds_from_origin &c1))
            (Int64.from_b_signed (microseconds_from_origin &c2))),
          &smaller)).
Qed.

End chronon. (* chronon *)

End CivilTime. (* CivilTime *)

Abbreviation CivilTime := CivilTime.T.
