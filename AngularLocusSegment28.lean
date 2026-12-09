import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((229675/269081),(.exclude (rewindRoute 34 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((276996/324521),(.exclude (rewindRoute 34 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((324317/379961),(.exclude (rewindRoute 34 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((47321/55440),(.exclude (rewindRoute 34 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((148893/174439),(.exclude (rewindRoute 35 30099407904 (.probe [true,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((101572/118999),(.exclude (rewindRoute 35 12919538720 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((54251/63559),(.exclude (rewindRoute 34 4329604128 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((61181/71678),(.exclude (rewindRoute 34 8624571424 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((6930/8119),(.exclude (rewindRoute 34 34636832 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((35839/41988),(.exclude (rewindRoute 31 2081457184 (.cut false (.lin 0 2 4) .emptyL)))),
  ((28909/33869),(.exclude (rewindRoute 31 1007715360 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((21979/25750),(.exclude (rewindRoute 30 470844448 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((37028/43381),(.exclude (rewindRoute 30 739279904 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((52077/61012),(.exclude (rewindRoute 31 1276150816 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((67126/78643),(.exclude (rewindRoute 31 202408992 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((15049/17631),(.exclude (rewindRoute 31 202408992 (.probe [false,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (412029/482722) (15049/17631)=true:=by decide +kernel
theorem locusSegment28 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((412029/482722):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((15049/17631):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (412029/482722) (15049/17631) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
