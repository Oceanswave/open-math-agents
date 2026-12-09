#!/usr/bin/env bash
set -eu
export LEAN_NAT_MAX_SIZE=4294967296
workspace=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
cd "$workspace"
python3 verify_longest_exception_runs.py
python3 verify_long_exception_bands.py
python3 verify_run_variation.py
python3 verify_certified_run_columns.py
python3 verify_pure_column_counts.py
python3 verify_adjacent_column_counts.py
python3 verify_boundary_run_counts.py
python3 verify_two_boundary_windows.py
python3 verify_all_exception_runs.py
sha256sum -c sha256.txt >/dev/null
python3 verify_residue_census.py
python3 verify_direct_count_subtotals.py
python3 verify_small_prime_translations.py
python3 verify_exception_moments.py
cd "$checkout"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  while IFS= read -r mod; do
    src="$mod.lean"
    if [ ! -s "$mod.olean" ] || [ "$src" -nt "$mod.olean" ]; then
      echo "Checking $mod"
      lean -j1 -DElab.async=false -s 65536 -o "$mod.olean" "$src"
    fi
  done < build-order.txt
  lean -j1 -s 65536 NoeVerified.lean
  lean -j1 -s 65536 FullCompressedReplay.lean
  lean -j1 -s 65536 LargestTwoExceptions.lean
  lean -j1 -s 65536 PrimeFourthResidueCensus.lean
  lean -j1 -s 65536 SmallPrimeTranslations.lean
  lean -j1 -s 65536 TranslatedExceptionClasses.lean
  lean -j1 -s 65536 ExceptionFirstMoments.lean
  lean -j1 -s 65536 ExceptionMomentTable.lean
  lean -j1 -s 65536 ActualMomentSubtotal.lean
  lean -j1 -s 65536 ExpandedMomentSubtotal.lean
  lean -j1 -s 65536 CrossMomentSubtotal.lean
  lean -j1 -s 65536 SevenMomentSubtotal.lean
  lean -j1 -s 65536 PureTailMomentSubtotal.lean
  lean -j1 -s 65536 Residue84MomentSubtotal.lean
  lean -j1 -s 65536 Residue150MomentSubtotal.lean
  lean -j1 -s 65536 Residue152MomentSubtotal.lean
  lean -j1 -s 65536 Residue151MomentSubtotal.lean
  lean -j1 -s 65536 Residue85MomentSubtotal.lean
  lean -j1 -s 65536 Residue86MomentSubtotal.lean
  lean -j1 -s 65536 Residue87MomentSubtotal.lean
  lean -j1 -s 65536 ExactExceptionValueSum.lean
  lean -j1 -s 65536 LongestExceptionRun.lean
  lean -j1 -s 65536 ExactLongestExceptionRuns.lean
  lean -j1 -s 65536 AllLongExceptionRuns.lean
  lean -j1 -s 65536 RunStartVariation.lean
  lean -j1 -s 65536 VerifiedRunColumns.lean
  lean -j1 -s 65536 PureColumnCounts59.lean
  lean -j1 -s 65536 AdjacentColumnCounts224.lean
  lean -j1 -s 65536 AdjacentColumnCounts236.lean
  lean -j1 -s 65536 AdjacentColumnCounts238.lean
  lean -j1 -s 65536 AdjacentColumnCounts240.lean
' bash "$workspace"
