# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: MIT

"""Write the fixtures of the oracle's test.

fixtures/input.txt holds one query a line and fixtures/expected.txt the
result of each. The results are worked out here and not by the oracle, with
models that share no code with it:

- exact intervals, from the wording of Allen and of the CQL specification;
- intervals with uncertain ends, from a second implementation of the
  three-valued comparisons;
- instants, from the calendar of Python's datetime;
- the comparison of two date-times by precision, from the wording of the CQL
  specification, on lists of the fields that each value writes.

The build does not run this script: the two files it writes are in the
repository, and the test only compares the oracle with them. Run it by hand
to see where a result comes from, or to add queries:

    python3 oracle/generate_fixtures.py

It needs nothing beyond the standard library. A directory given as the first
argument takes the two files instead of fixtures/.
"""

import calendar
import datetime
import pathlib
import random
import sys

# The finite chronons and the two infinities, as Chronon.v fixes them.
MAX = 10**18
MIN = -(10**18)
POSITIVE_INFINITY = 4 * 10**18
NEGATIVE_INFINITY = -4 * 10**18

# The three truth values in their order, so that min is the conjunction.
FALSE, UNKNOWN, TRUE = 0, 1, 2
KLEENE_TEXT = {FALSE: "false", UNKNOWN: "unknown", TRUE: "true"}

CONVERSES = {
    "after": "before",
    "met_by": "meets",
    "overlapped_by": "overlaps",
    "started_by": "starts",
    "contains": "during",
    "finished_by": "finishes",
}


def is_finite(chronon):
    return MIN <= chronon <= MAX


def exchanged(test):
    """The same test with the two intervals exchanged."""
    return lambda *ends: test(*ends[len(ends) // 2 :], *ends[: len(ends) // 2])


# ---------------------------------------------------------------------------
# Exact intervals [a, b] and [c, d], by the wording.
#
# Time is counted in chronons and both ends belong to an interval, so two
# intervals meet when the second starts at the chronon after the end of the
# first. An infinity is next to nothing.
# ---------------------------------------------------------------------------


def is_adjacent(b, c):
    return is_finite(b) and is_finite(c) and c == b + 1


def shares_a_chronon(a, b, c, d):
    return max(a, c) <= min(b, d)


ALLEN_EXACT = {
    "before": lambda a, b, c, d: b < c and not is_adjacent(b, c),
    "meets": lambda a, b, c, d: is_adjacent(b, c),
    "overlaps": lambda a, b, c, d: a < c and c <= b and b < d,
    "starts": lambda a, b, c, d: a == c and b < d,
    "during": lambda a, b, c, d: c < a and b < d,
    "finishes": lambda a, b, c, d: c < a and b == d,
    "equals": lambda a, b, c, d: a == c and b == d,
}
for converse, relation in CONVERSES.items():
    ALLEN_EXACT[converse] = exchanged(ALLEN_EXACT[relation])

# The KAllen operators on exact intervals, where each is the interval
# operator of CQL of the same name: CQL 2.0.0, Appendix B, "Interval
# Operators". "Properly includes" is "includes" and "not the same interval";
# "overlaps" is a shared point.
OPERATOR_EXACT = {
    "before": lambda a, b, c, d: b < c,
    "same_or_before": lambda a, b, c, d: b <= c,
    "meets_before": lambda a, b, c, d: is_adjacent(b, c),
    "meets": lambda a, b, c, d: is_adjacent(b, c) or is_adjacent(d, a),
    "overlaps": lambda a, b, c, d: shares_a_chronon(a, b, c, d),
    "overlaps_before": lambda a, b, c, d: shares_a_chronon(a, b, c, d) and a < c,
    "overlaps_after": lambda a, b, c, d: shares_a_chronon(a, b, c, d) and b > d,
    "starts": lambda a, b, c, d: a == c and b <= d,
    "ends": lambda a, b, c, d: a >= c and b == d,
    "includes": lambda a, b, c, d: a <= c and b >= d,
    "properly_includes": lambda a, b, c, d: a <= c and b >= d and (a, b) != (c, d),
}
for converse, operator in {
    "after": "before",
    "same_or_after": "same_or_before",
    "meets_after": "meets_before",
    "included_in": "includes",
    "properly_included_in": "properly_includes",
}.items():
    OPERATOR_EXACT[converse] = exchanged(OPERATOR_EXACT[operator])


def classification(a, b, c, d):
    """The one relation of Allen between [a, b] and [c, d]."""
    holding = [name for name, test in ALLEN_EXACT.items() if test(a, b, c, d)]
    assert len(holding) == 1, (a, b, c, d, holding)
    return holding[0]


# ---------------------------------------------------------------------------
# Uncertain ends: an instant is (earliest, latest), an interval is
# (lower end, upper end), and a comparison returns one of three values.
# ---------------------------------------------------------------------------


def lt(i, j):
    if i[1] < j[0]:
        return TRUE
    return UNKNOWN if i[0] < j[1] else FALSE


def le(i, j):
    if i[1] <= j[0]:
        return TRUE
    return UNKNOWN if i[0] <= j[1] else FALSE


def eq(i, j):
    return min(le(i, j), le(j, i))


def next_chronon(chronon):
    """The next chronon; the latest finite one and an infinity stay."""
    return chronon + 1 if is_finite(chronon) and chronon < MAX else chronon


def step(i):
    return (next_chronon(i[0]), next_chronon(i[1]))


ALLEN = {
    "before": lambda x, y: lt(step(x[1]), y[0]),
    "meets": lambda x, y: min(lt(x[1], y[0]), le(y[0], step(x[1]))),
    "overlaps": lambda x, y: min(min(lt(x[0], y[0]), le(y[0], x[1])), lt(x[1], y[1])),
    "starts": lambda x, y: min(eq(x[0], y[0]), lt(x[1], y[1])),
    "during": lambda x, y: min(lt(y[0], x[0]), lt(x[1], y[1])),
    "finishes": lambda x, y: min(lt(y[0], x[0]), eq(x[1], y[1])),
    "equals": lambda x, y: min(eq(x[0], y[0]), eq(x[1], y[1])),
}
for converse, relation in CONVERSES.items():
    ALLEN[converse] = exchanged(ALLEN[relation])


def span(i, j):
    return (min(i[0], j[0]), max(i[1], j[1]))


def intersection(i, j):
    return (max(i[0], j[0]), min(i[1], j[1]))


def union(k1, k2):
    """A key is (hull, kernel); the hull grows and the kernel shrinks."""
    (hull1, kernel1), (hull2, kernel2) = k1, k2
    return (
        (span(hull1[0], hull2[0]), span(hull1[1], hull2[1])),
        (intersection(kernel1[0], kernel2[0]), intersection(kernel1[1], kernel2[1])),
    )


def is_consistent(mode, relation, key, searched):
    hull, kernel = key
    may_match = ALLEN[relation](hull, searched) != FALSE
    if mode == "must_match":
        return may_match and ALLEN[relation](kernel, searched) == TRUE
    return may_match


def make_interval(lower_bound, lower, upper, upper_bound):
    """The closed interval of two written ends, or None when there is none.

    Only for small finite chronons, where an open end moves by one.
    """
    if lower_bound == "open":
        lower = (lower[0] + 1, lower[1] + 1)
    if upper_bound == "open":
        upper = (upper[0] - 1, upper[1] - 1)
    ends_are_valid = lower[0] <= lower[1] and upper[0] <= upper[1]
    is_inverted = upper[1] < lower[0]
    return (lower, upper) if ends_are_valid and not is_inverted else None


# ---------------------------------------------------------------------------
# Instants: the range of chronons of a date-time read down to a precision.
# Chronon 0 is 2000-01-01 00:00:00 at offset 0, and a chronon is a
# microsecond.
# ---------------------------------------------------------------------------

ORIGIN = datetime.datetime(2000, 1, 1)
MICROSECOND = datetime.timedelta(microseconds=1)


def microseconds_from_origin(moment):
    return (moment - ORIGIN) // MICROSECOND


MICROSECONDS_IN_DAY = 24 * 60 * 60 * 10**6


def unit_length(precision, year, month):
    """The microseconds in the unit that a precision reads to."""
    if precision == "year":
        return (366 if calendar.isleap(year) else 365) * MICROSECONDS_IN_DAY
    if precision == "month":
        return calendar.monthrange(year, month)[1] * MICROSECONDS_IN_DAY
    return {
        "day": MICROSECONDS_IN_DAY,
        "hour": 60 * 60 * 10**6,
        "minute": 60 * 10**6,
        "second": 10**6,
        "millisecond": 1000,
        "microsecond": 1,
    }[precision]


def instant(precision, year, month, day, hour, minute, second, microsecond, offset):
    """The first and the last chronon, with the offset in minutes taken off.

    The last chronon is the first plus the length of the unit, less one. It
    is not found by going one unit on from the first, because datetime
    cannot hold the moment after 9999-12-31.
    """
    if precision == "year":
        first = datetime.datetime(year, 1, 1)
    elif precision == "month":
        first = datetime.datetime(year, month, 1)
    elif precision == "day":
        first = datetime.datetime(year, month, day)
    elif precision == "hour":
        first = datetime.datetime(year, month, day, hour)
    elif precision == "minute":
        first = datetime.datetime(year, month, day, hour, minute)
    elif precision == "second":
        first = datetime.datetime(year, month, day, hour, minute, second)
    elif precision == "millisecond":
        first = datetime.datetime(
            year, month, day, hour, minute, second, microsecond - microsecond % 1000
        )
    else:
        first = datetime.datetime(year, month, day, hour, minute, second, microsecond)
    start = microseconds_from_origin(first) - offset * 60 * 10**6
    return start, start + unit_length(precision, year, month) - 1


# ---------------------------------------------------------------------------
# The comparison of two date-times by precision. CQL 2.0.0, Appendix B,
# "Comparison Operators": the fields are compared from the year down; two
# that differ decide, a field that only one value has gives null, and where
# the fields end the two values are tied. Seconds and milliseconds are one
# field, a decimal, and milliseconds that are not there count as .0.
# ---------------------------------------------------------------------------


def written_fields(
    precision, year, month, day, hour, minute, second, microsecond, offset
):
    """The fields that a date-time writes, from the year down.

    The second and its fraction are one field, counted in microseconds; the
    part of the fraction that the precision does not reach is zero. The
    offset is no field: the rule is for two values of one offset.
    """
    count = {"year": 1, "month": 2, "day": 3, "hour": 4, "minute": 5}.get(precision, 6)
    fraction = {
        "millisecond": microsecond - microsecond % 1000,
        "microsecond": microsecond,
    }.get(precision, 0)
    return [year, month, day, hour, minute, second * 10**6 + fraction][:count]


def cql_compare(first, second):
    """-1 or 1 when a field decides, 0 for a tie, None for the null of CQL.

    The two arguments are lists of written fields. The fields that both
    write are compared in order; when all of those are the same, the values
    are tied if neither writes more, and else one has a field that the other
    has not.
    """
    for a, b in zip(first, second):
        if a != b:
            return -1 if a < b else 1
    return 0 if len(first) == len(second) else None


CQL_COMPARISONS = {
    "equal": lambda outcome: outcome == 0,
    "less": lambda outcome: outcome < 0,
    "less_or_equal": lambda outcome: outcome <= 0,
}


# ---------------------------------------------------------------------------
# The queries, in the notation of the oracle.
# ---------------------------------------------------------------------------


def exact_interval(a, b):
    return ((a, a), (b, b))


def interval_text(x):
    return f"{x[0][0]} {x[0][1]} {x[1][0]} {x[1][1]}"


def key_text(key):
    return f"{interval_text(key[0])} {interval_text(key[1])}"


def bool_text(value):
    return "true" if value else "false"


def queries_and_results():
    queries = []
    results = []

    def ask(query, result):
        queries.append(query)
        results.append(result)

    names = list(ALLEN)

    # Each pair is in a different relation of Allen; three pairs touch the
    # latest finite chronon and the infinities.
    exact_pairs = [
        ((1, 2), (4, 5)),
        ((1, 2), (3, 5)),
        ((1, 3), (2, 5)),
        ((1, 2), (1, 5)),
        ((2, 3), (1, 5)),
        ((3, 5), (1, 5)),
        ((1, 5), (1, 5)),
        ((MAX - 1, MAX), (POSITIVE_INFINITY, POSITIVE_INFINITY)),
        ((NEGATIVE_INFINITY, MIN), (MIN + 1, 1)),
        ((MAX, MAX), (MAX, POSITIVE_INFINITY)),
    ]

    # Relations on exact intervals: two that are picked by position, and the
    # one that holds.
    for position, ((a, b), (c, d)) in enumerate(exact_pairs):
        chosen = (
            names[position % 13],
            names[(position + 7) % 13],
            classification(a, b, c, d),
        )
        for relation in chosen:
            ask(
                f"holds {relation} {interval_text(exact_interval(a, b))}"
                f" {interval_text(exact_interval(c, d))}",
                bool_text(ALLEN_EXACT[relation](a, b, c, d)),
            )

    # Relations on intervals with uncertain ends.
    uncertain_pairs = [
        (((1, 1), (2, 6)), ((4, 4), (5, 5))),
        (((1, 3), (4, 6)), ((2, 2), (9, 9))),
        (((1, 2), (5, 5)), ((1, 2), (5, 7))),
        (
            ((3, 3), (MAX, POSITIVE_INFINITY)),
            ((4, 4), (POSITIVE_INFINITY, POSITIVE_INFINITY)),
        ),
    ]
    for position, (x, y) in enumerate(uncertain_pairs):
        for relation in names[position::4]:
            ask(
                f"holds {relation} {interval_text(x)} {interval_text(y)}",
                KLEENE_TEXT[ALLEN[relation](x, y)],
            )

    # The KAllen operators on exact intervals, two pairs for each.
    operator_pairs = [
        ((1, 2), (3, 5)),
        ((1, 3), (3, 5)),
        ((1, 5), (2, 4)),
        ((1, 5), (1, 5)),
        ((2, 5), (1, 5)),
        ((1, 2), (4, 5)),
    ]
    for position, operator in enumerate(OPERATOR_EXACT):
        for (a, b), (c, d) in (
            operator_pairs[position % 6],
            operator_pairs[(position + 3) % 6],
        ):
            ask(
                f"operator {operator} {interval_text(exact_interval(a, b))}"
                f" {interval_text(exact_interval(c, d))}",
                bool_text(OPERATOR_EXACT[operator](a, b, c, d)),
            )

    # The relation between two exact intervals: the pairs above, and six
    # more for the converses.
    converse_pairs = [
        ((4, 5), (1, 2)),
        ((3, 5), (1, 2)),
        ((2, 5), (1, 3)),
        ((1, 5), (1, 2)),
        ((1, 5), (2, 3)),
        ((1, 5), (3, 5)),
    ]
    for (a, b), (c, d) in exact_pairs + converse_pairs:
        ask(f"classification {a} {b} {c} {d}", classification(a, b, c, d))

    # A key over three rows, built in two steps, and searches under it.
    rows = [((1, 2), (3, 5)), ((2, 2), (4, 6)), ((1, 1), (2, 3))]
    leaves = [(row, row) for row in rows]
    two_rows = union(leaves[0], leaves[1])
    three_rows = union(two_rows, leaves[2])
    ask(f"union {key_text(leaves[0])} {key_text(leaves[1])}", key_text(two_rows))
    ask(f"union {key_text(two_rows)} {key_text(leaves[2])}", key_text(three_rows))
    searches = [
        ("before", ((7, 7), (9, 9))),
        ("after", ((7, 7), (9, 9))),
        ("overlaps", ((3, 4), (8, 8))),
        ("before", ((5, 6), (9, 9))),
    ]
    for mode in ("must_match", "may_match"):
        for relation, searched in searches:
            ask(
                f"consistent {mode} {relation} {key_text(three_rows)}"
                f" {interval_text(searched)}",
                bool_text(is_consistent(mode, relation, three_rows, searched)),
            )

    # Written ends, open and closed.
    written = [
        ("open", (5, 5), (9, 9), "open"),
        ("open", (5, 5), (6, 6), "open"),
        ("closed", (5, 5), (5, 5), "closed"),
        ("closed", (9, 9), (5, 5), "closed"),
        ("closed", (5, 9), (6, 8), "open"),
        ("open", (1, 4), (2, 3), "closed"),
    ]
    for lower_bound, lower, upper, upper_bound in written:
        made = make_interval(lower_bound, lower, upper, upper_bound)
        ask(
            f"interval {lower_bound} {lower[0]} {lower[1]} {upper[0]} {upper[1]}"
            f" {upper_bound}",
            interval_text(made) if made else "none",
        )
    # No chronon follows the latest finite one, so this open end has no
    # closed form.
    ask(
        f"interval open {MAX} {MAX} {POSITIVE_INFINITY} {POSITIVE_INFINITY} closed",
        "none",
    )

    # One date-time read to each precision, then the ends of the calendar.
    fields = (2026, 5, 20, 13, 45, 10, 123456, 120)
    for precision in (
        "year",
        "month",
        "day",
        "hour",
        "minute",
        "second",
        "millisecond",
        "microsecond",
    ):
        first, last = instant(precision, *fields)
        ask(f"instant {precision} " + " ".join(map(str, fields)), f"{first} {last}")
    for precision, fields in (
        ("day", (2000, 1, 1, 1, 0, 0, 0, 60)),
        ("month", (2024, 2, 29, 23, 59, 59, 999999, -300)),
        ("year", (1, 1, 1, 0, 0, 0, 0, 0)),
        ("microsecond", (9999, 12, 31, 23, 59, 59, 999999, 0)),
    ):
        first, last = instant(precision, *fields)
        ask(f"instant {precision} " + " ".join(map(str, fields)), f"{first} {last}")

    # Numbers that name no civil time: a day past its month, a thirteenth
    # month, an hour of 24, a year past 9999, an offset past 14 hours, a
    # year of 0.
    for fields in (
        "day 2026 2 30 0 0 0 0 0",
        "day 2026 13 1 0 0 0 0 0",
        "hour 2026 5 20 24 0 0 0 0",
        "day 10000 1 1 0 0 0 0 0",
        "day 2026 5 20 0 0 0 0 841",
        "day 0 1 1 0 0 0 0 0",
    ):
        ask("instant " + fields, "none")

    def ask_instant(precision, fields):
        first, last = instant(precision, *fields)
        ask(f"instant {precision} " + " ".join(map(str, fields)), f"{first} {last}")

    # The leap rule: a year and its February, for years on both sides of
    # each clause of the rule and at the ends of the calendar.
    for year in (1, 4, 100, 400, 1900, 2000, 2023, 2024, 2100, 2400, 9996, 9999):
        ask_instant("year", (year, 6, 15, 12, 0, 0, 0, 0))
        ask_instant("month", (year, 2, 10, 12, 0, 0, 0, 0))

    # Every month of a common year and of a leap year.
    for year in (2023, 2024):
        for month in range(1, 13):
            ask_instant("month", (year, month, 15, 12, 34, 56, 789012, 0))

    # A day at the ends of a month, of a year and of the calendar, at the
    # greatest offset either way and at none.
    for year, month, day in (
        (2024, 2, 29),
        (2023, 2, 28),
        (2024, 12, 31),
        (2023, 1, 1),
        (1, 1, 1),
        (9999, 12, 31),
    ):
        for offset in (-840, 0, 840):
            ask_instant("day", (year, month, day, 7, 8, 9, 10, offset))

    # The fields of the clock at the two ends of a day and inside it.
    for clock in ((0, 0, 0, 0), (23, 59, 59, 999999), (12, 0, 0, 500)):
        for precision in ("hour", "minute", "second", "millisecond", "microsecond"):
            ask_instant(precision, (2026, 11, 22, *clock, 330))

    # Date-times drawn at random, each read to a precision drawn at random.
    # The seed is fixed, so the same queries are written every time.
    draw = random.Random(2026)
    precisions = (
        "year",
        "month",
        "day",
        "hour",
        "minute",
        "second",
        "millisecond",
        "microsecond",
    )
    for _ in range(40):
        year = draw.randint(1, 9999)
        month = draw.randint(1, 12)
        fields = (
            year,
            month,
            draw.randint(1, calendar.monthrange(year, month)[1]),
            draw.randint(0, 23),
            draw.randint(0, 59),
            draw.randint(0, 59),
            draw.randint(0, 999999),
            draw.randint(-840, 840),
        )
        ask_instant(draw.choice(precisions), fields)

    # More numbers that name no civil time: a 29th of February in a common
    # year and in a century year that is not leap, a 31st of April, a
    # minute, a second and a microsecond past their bounds, a month, a day
    # and an hour below theirs, and the first offset out of range either
    # way.
    for fields in (
        "day 2023 2 29 0 0 0 0 0",
        "day 1900 2 29 0 0 0 0 0",
        "day 2024 4 31 0 0 0 0 0",
        "minute 2026 5 20 0 60 0 0 0",
        "second 2026 5 20 0 0 60 0 0",
        "microsecond 2026 5 20 0 0 0 1000000 0",
        "day 2026 0 1 0 0 0 0 0",
        "day 2026 5 0 0 0 0 0 0",
        "hour 2026 5 20 -1 0 0 0 0",
        "day 2026 5 20 0 0 0 0 -841",
        "year 2026 5 20 0 0 0 0 841",
    ):
        ask("instant " + fields, "none")

    def ask_comparison(name, first, second):
        """first and second are a precision and the eight numbers."""
        outcome = cql_compare(written_fields(*first), written_fields(*second))
        if outcome is None:
            result = UNKNOWN
        else:
            result = TRUE if CQL_COMPARISONS[name](outcome) else FALSE
        words = [name, *map(str, first), *map(str, second)]
        ask("compare " + " ".join(words), KLEENE_TEXT[result])

    # Two date-times by precision, each pair under the three comparisons:
    # a tie at the month, though the days that are not read differ; the
    # same two days, which the day decides; a month against a day of it,
    # either way round, where only one writes the day; two months that
    # differ; a month after a day, decided before the day is reached; a tie
    # at the year; a year against a microsecond of the next year.
    # Then the second with its fraction as one field: a second against the
    # same second with a fraction of zero, a tie; the fraction that the
    # second does not read counts as zero; a second against half a second
    # later; a millisecond against a microsecond inside it and against its
    # first one; a minute against a second of it, where only one writes the
    # second; two hours; one microsecond with itself. Last, two offsets:
    # the fields are compared as they are written.
    for first, second in (
        (("month", 2026, 5, 3, 0, 0, 0, 0, 0), ("month", 2026, 5, 20, 0, 0, 0, 0, 0)),
        (("day", 2026, 5, 3, 0, 0, 0, 0, 0), ("day", 2026, 5, 20, 0, 0, 0, 0, 0)),
        (("month", 2026, 5, 3, 0, 0, 0, 0, 0), ("day", 2026, 5, 20, 0, 0, 0, 0, 0)),
        (("day", 2026, 5, 20, 0, 0, 0, 0, 0), ("month", 2026, 5, 3, 0, 0, 0, 0, 0)),
        (("month", 2026, 5, 3, 0, 0, 0, 0, 0), ("month", 2026, 7, 3, 0, 0, 0, 0, 0)),
        (("month", 2026, 7, 3, 0, 0, 0, 0, 0), ("day", 2026, 5, 20, 0, 0, 0, 0, 0)),
        (("year", 2026, 5, 3, 0, 0, 0, 0, 0), ("year", 2026, 11, 22, 7, 8, 9, 10, 0)),
        (
            ("year", 2025, 12, 31, 0, 0, 0, 0, 0),
            ("microsecond", 2026, 1, 1, 0, 0, 0, 0, 0),
        ),
        (
            ("second", 2026, 5, 20, 10, 0, 0, 0, 0),
            ("millisecond", 2026, 5, 20, 10, 0, 0, 0, 0),
        ),
        (
            ("second", 2026, 5, 20, 10, 0, 0, 999999, 0),
            ("millisecond", 2026, 5, 20, 10, 0, 0, 0, 0),
        ),
        (
            ("second", 2026, 5, 20, 10, 0, 0, 0, 0),
            ("millisecond", 2026, 5, 20, 10, 0, 0, 500000, 0),
        ),
        (
            ("millisecond", 2026, 5, 20, 10, 0, 0, 123456, 0),
            ("microsecond", 2026, 5, 20, 10, 0, 0, 123456, 0),
        ),
        (
            ("millisecond", 2026, 5, 20, 10, 0, 0, 123456, 0),
            ("microsecond", 2026, 5, 20, 10, 0, 0, 123000, 0),
        ),
        (
            ("minute", 2026, 5, 20, 10, 30, 0, 0, 0),
            ("second", 2026, 5, 20, 10, 30, 0, 0, 0),
        ),
        (("hour", 2026, 5, 20, 10, 0, 0, 0, 0), ("hour", 2026, 5, 20, 11, 0, 0, 0, 0)),
        (
            ("microsecond", 9999, 12, 31, 23, 59, 59, 999999, 0),
            ("microsecond", 9999, 12, 31, 23, 59, 59, 999999, 0),
        ),
        (
            ("hour", 2026, 5, 20, 10, 0, 0, 0, 120),
            ("hour", 2026, 5, 20, 10, 0, 0, 0, 0),
        ),
    ):
        for name in CQL_COMPARISONS:
            ask_comparison(name, first, second)

    # Pairs drawn at random. The second date-time has the fields of the
    # first up to a place drawn at random and its own from there on, so the
    # comparison can end at any field; the offset is that of the first.
    for _ in range(60):
        numbers = []
        for _ in range(2):
            year = draw.randint(1, 9999)
            month = draw.randint(1, 12)
            numbers.append(
                [
                    year,
                    month,
                    draw.randint(1, 28),
                    draw.randint(0, 23),
                    draw.randint(0, 59),
                    draw.randint(0, 59),
                    draw.randint(0, 999999),
                ]
            )
        place = draw.randint(0, 7)
        offset = draw.randint(-840, 840)
        first = (draw.choice(precisions), *numbers[0], offset)
        second = (
            draw.choice(precisions),
            *numbers[0][:place],
            *numbers[1][place:],
            offset,
        )
        ask_comparison(draw.choice(list(CQL_COMPARISONS)), first, second)

    # A date-time that names no civil time, on either side.
    ask("compare equal day 2026 2 30 0 0 0 0 0 day 2026 5 20 0 0 0 0 0", "none")
    ask("compare less day 2026 5 20 0 0 0 0 0 hour 2026 5 20 24 0 0 0 0", "none")

    # Queries that the oracle refuses.
    ask(
        "compare same day 2026 5 3 0 0 0 0 0 day 2026 5 20 0 0 0 0 0",
        "error: not a comparison: same",
    )
    ask(
        "compare same day 2026 2 30 0 0 0 0 0 day 2026 5 20 0 0 0 0 0",
        "error: not a comparison: same",
    )
    ask("holds within 1 1 2 2 4 4 5 5", "error: not a relation: within")
    ask("operator precedes 1 1 2 2 4 4 5 5", "error: not an operator: precedes")
    ask(
        f"holds before 1 1 2 2 4 4 5 {MAX + 1}",
        f"error: not a chronon: {MAX + 1}",
    )
    ask("classification 1 2 3", "error: not a query")
    ask("classification 1 2 3 x", "error: not a number: x")

    return queries, results


def main():
    if len(sys.argv) > 1:
        directory = pathlib.Path(sys.argv[1])
    else:
        directory = pathlib.Path(__file__).resolve().parent / "fixtures"
    queries, results = queries_and_results()
    (directory / "input.txt").write_text("\n".join(queries) + "\n")
    (directory / "expected.txt").write_text("\n".join(results) + "\n")
    print(f"{len(queries)} queries written to {directory}")


if __name__ == "__main__":
    main()
