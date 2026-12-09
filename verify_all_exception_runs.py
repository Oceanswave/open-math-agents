"""Check the full residue table, the final 11 window counts and the adjacent-pair total."""
import csv
from verify_two_boundary_windows import p,run
if __name__=='__main__':
    run(240)
    with (p/'fourth-run-columns.tsv').open() as f:
        table=list(csv.DictReader(f,delimiter='\t'))
    population=sum(int(q['missing']) for q in table)
    starts=sum(int(q['run_starts']) for q in table)
    pairs=sum(int(q['missing'])-int(q['run_starts']) for q in table)
    assert (population,starts,pairs)==(31332338304,2840984453,28491353851)
    print(f'{pairs:,} consecutive pairs and {starts:,} last elements partition all {population:,} exceptions.')

