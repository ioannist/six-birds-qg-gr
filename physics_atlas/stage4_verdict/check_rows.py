"""Cross-check the displayed table against the frozen alphabet and proved case formulas."""
import csv
import itertools
from pathlib import Path


def check(path):
    tri = ("pos", "neg", "unknown")
    mechanisms = ("seqAGBG", "direct", "unresolved")
    comparators = ("gpt", "alg", "sec", "nc", "qft")
    keys = list(itertools.product(tri, mechanisms, tri, tri, tri, comparators))
    with path.open(newline="") as stream:
        header, *rows = csv.reader(stream)
    assert header == (
        "med mechanism gie order hybrid comparator headline inhabited models_covered "
        "JOIN SHADOW_Q SHADOW_G FORECLOSURE report reason_if_null_compatible "
        "reason_if_no_null_compatible"
    ).split()
    assert len(rows) == len(set(keys)) == 1215
    support, covered, headlines = [0] * 4, 0, 0
    for key, row in zip(keys, rows, strict=True):
        assert tuple(row[:6]) == key and len(row) == len(header), key
        _, mechanism, gie, order, _, _ = key
        direct = mechanism == "direct"
        headline = mechanism == "seqAGBG" and gie == order == "pos"
        flags = [headline, True, direct, True, True, True, direct]
        assert row[6:13] == [str(v).lower() for v in flags], key
        assert row[13:] == ["UNDETERMINED", "noContact",
                            "multipleLabels" if direct else "unclassifiedModel"], key
        for index, value in enumerate(row[9:13]):
            support[index] += int(value == "true")
        covered += int(row[8] == "true")
        headlines += int(row[6] == "true")
    assert support == [1215, 1215, 1215, 405] and covered == 405 and headlines == 45
    print(f"PASS {len(rows)} distinct rows, {headlines} headline rows, {covered} covered")
    print(f"Label counts {support}, no conclusive row")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the display check")
    check(Path(__file__).with_name("rows.csv"))
