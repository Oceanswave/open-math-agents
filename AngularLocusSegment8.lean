import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((3450458/4042463),(.exclude (rewindRoute 45 13229607650336 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1842937/2159135),(.exclude (rewindRoute 44 4433514628128 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2078353/2434942),(.exclude (rewindRoute 44 8831561139232 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((235416/275807),(.exclude (rewindRoute 44 35468117024 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((1217471/1426356),(.exclude (rewindRoute 41 2131412157472 (.cut false (.lin 0 2 4) .emptyL)))),
  ((982055/1150549),(.exclude (rewindRoute 41 1031900529696 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((746639/874742),(.exclude (rewindRoute 40 482144715808 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1257862/1473677),(.exclude (rewindRoute 40 757022622752 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((511223/598935),(.exclude (rewindRoute 40 207266808864 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((1809476/2119933),(.exclude (rewindRoute 41 1993973204000 (.cut false (.lin 0 2 4) .emptyL)))),
  ((1298253/1520998),(.exclude (rewindRoute 41 894461576224 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2085283/2443061),(.exclude (rewindRoute 41 1444217390112 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((787030/922063),(.exclude (rewindRoute 41 344705762336 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((3423927/4011380),(.exclude (rewindRoute 43 8316165063712 (.cut false (.lin 0 2 4) .emptyL)))),
  ((2636897/3089317),(.exclude (rewindRoute 43 3918118552608 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1849867/2167254),(.exclude (rewindRoute 42 1719095297056 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (5057979/5925791) (1849867/2167254)=true:=by decide +kernel
theorem locusSegment8 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((5057979/5925791):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((1849867/2167254):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (5057979/5925791) (1849867/2167254) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
