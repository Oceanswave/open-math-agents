import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((53229562/62362311),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((62324263/73017416),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((71418964/83672521),(.exclude (rewindRoute 54 9078737338401824 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((80513665/94327626),(.exclude (rewindRoute 55 18085936593142816 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((9094701/10655105),(.exclude (rewindRoute 55 71538083660832 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((46812149/54843844),(.exclude (rewindRoute 52 4364031478498336 (.cut false (.lin 0 2 4) .emptyL)))),
  ((37717448/44188739),(.exclude (rewindRoute 52 2112231664813088 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((28622747/33533634),(.exclude (rewindRoute 51 986331757970464 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((19528046/22878529),(.exclude (rewindRoute 50 423381804549152 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((10433345/12223424),(.exclude (rewindRoute 49 141906827838496 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((11771989/13791743),(.exclude (rewindRoute 49 282644316193824 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1338644/1568319),(.exclude (rewindRoute 49 1169339483168 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((6969027/8164723),(.exclude (rewindRoute 46 68239548777504 (.cut false (.lin 0 2 4) .emptyL)))),
  ((5630383/6596404),(.exclude (rewindRoute 46 33055176688672 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((4291739/5028085),(.exclude (rewindRoute 45 15462990644256 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((7244834/8487851),(.exclude (rewindRoute 45 24259083666464 (.probe [true] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (44134861/51707206) (7244834/8487851)=true:=by decide +kernel
theorem locusSegment10 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((44134861/51707206):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((7244834/8487851):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (44134861/51707206) (7244834/8487851) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
