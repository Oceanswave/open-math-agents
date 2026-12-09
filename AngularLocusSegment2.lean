import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((1317/1543),(.exclude (rewindRoute 18 17440 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1486/1741),(.exclude (rewindRoute 23 4211744 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((169/198),(.exclude (rewindRoute 23 17440 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((711/833),(.exclude (rewindRoute 19 492576 (.cut false (.lin 0 2 4) .emptyL)))),
  ((542/635),(.exclude (rewindRoute 19 230432 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((373/437),(.exclude (rewindRoute 18 99360 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1323/1550),(.exclude (rewindRoute 20 951328 (.cut false (.lin 0 2 4) .emptyL)))),
  ((950/1113),(.exclude (rewindRoute 20 427040 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1527/1789),(.exclude (rewindRoute 20 689184 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((577/676),(.exclude (rewindRoute 20 164896 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((1935/2267),(.exclude (rewindRoute 21 1868832 (.cut false (.lin 0 2 4) .emptyL)))),
  ((1358/1591),(.exclude (rewindRoute 21 820256 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2139/2506),(.exclude (rewindRoute 21 1344544 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((2920/3421),(.exclude (rewindRoute 22 2393120 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((781/915),(.exclude (rewindRoute 22 295968 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((3328/3899),(.exclude (rewindRoute 23 7898144 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (1148/1345) (3328/3899)=true:=by decide +kernel
theorem locusSegment2 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((1148/1345):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((3328/3899):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (1148/1345) (3328/3899) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
