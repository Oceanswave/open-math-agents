import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((2547/2984),(.exclude (rewindRoute 23 3703840 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1766/2069),(.exclude (rewindRoute 22 1606688 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2751/3223),(.exclude (rewindRoute 22 2655264 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((3736/4377),(.exclude (rewindRoute 23 4752416 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((4721/5531),(.exclude (rewindRoute 23 558112 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((5706/6685),(.exclude (rewindRoute 23 558112 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((6691/7839),(.exclude (rewindRoute 23 558112 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((7676/8993),(.exclude (rewindRoute 23 558112 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((8661/10147),(.exclude (rewindRoute 28 134775840 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((985/1154),(.exclude (rewindRoute 28 558112 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((4144/4855),(.exclude (rewindRoute 24 15762464 (.cut false (.lin 0 2 4) .emptyL)))),
  ((3159/3701),(.exclude (rewindRoute 24 7373856 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2174/2547),(.exclude (rewindRoute 23 3179552 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((5537/6487),(.exclude (rewindRoute 24 13665312 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((3363/3940),(.exclude (rewindRoute 24 5276704 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((11278/13213),(.exclude (rewindRoute 26 59802656 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (3328/3899) (11278/13213)=true:=by decide +kernel
theorem locusSegment3 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((3328/3899):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((11278/13213):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (3328/3899) (11278/13213) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
