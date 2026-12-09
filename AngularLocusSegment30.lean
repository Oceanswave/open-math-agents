import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((6149/7204),(.exclude (rewindRoute 26 65045536 (.cut false (.lin 0 2 4) .emptyL)))),
  ((4960/5811),(.exclude (rewindRoute 26 31491104 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((3771/4418),(.exclude (rewindRoute 25 14713888 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((6353/7443),(.exclude (rewindRoute 25 23102496 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((8935/10468),(.exclude (rewindRoute 26 39879712 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((11517/13493),(.exclude (rewindRoute 26 6325280 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((14099/16518),(.exclude (rewindRoute 26 6325280 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((16681/19543),(.exclude (rewindRoute 26 6325280 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((19263/22568),(.exclude (rewindRoute 26 6325280 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((21845/25593),(.exclude (rewindRoute 31 1080067104 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2582/3025),(.exclude (rewindRoute 31 6325280 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((11721/13732),(.exclude (rewindRoute 27 127960096 (.cut false (.lin 0 2 4) .emptyL)))),
  ((9139/10707),(.exclude (rewindRoute 27 60851232 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((6557/7682),(.exclude (rewindRoute 26 27296800 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((3975/4657),(.exclude (rewindRoute 24 10519584 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((5368/6289),(.exclude (rewindRoute 24 2130976 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (1189/1393) (5368/6289)=true:=by decide +kernel
theorem locusSegment30 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((1189/1393):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((5368/6289):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (1189/1393) (5368/6289) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
