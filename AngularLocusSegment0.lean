import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((139/163),(.exclude (rewindRoute 13 544 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((168/197),(.exclude (rewindRoute 13 544 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((365/428),(.exclude (rewindRoute 13 544 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((197/231),(.exclude (rewindRoute 13 544 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((817/958),(.exclude (rewindRoute 13 544 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((620/727),(.exclude (rewindRoute 20 459296 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((423/496),(.exclude (rewindRoute 19 197152 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((226/265),(.exclude (rewindRoute 18 66080 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((255/299),(.exclude (rewindRoute 18 131616 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((29/34),(.exclude (rewindRoute 18 544 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((122/143),(.exclude (rewindRoute 14 15392 (.cut false (.lin 0 2 4) .emptyL)))),
  ((93/109),(.exclude (rewindRoute 14 7200 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((157/184),(.exclude (rewindRoute 14 11296 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((64/75),(.exclude (rewindRoute 14 3104 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((227/266),(.exclude (rewindRoute 15 29728 (.cut false (.lin 0 2 4) .emptyL)))),
  ((163/191),(.exclude (rewindRoute 15 13344 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (13971/16384) (163/191)=true:=by decide +kernel
theorem locusSegment0 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((13971/16384):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((163/191):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (13971/16384) (163/191) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
