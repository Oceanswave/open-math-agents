import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((2912704/3412445),(.exclude (rewindRoute 42 2818606924832 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((3975541/4657636),(.exclude (rewindRoute 43 5017630180384 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((5038378/5902827),(.exclude (rewindRoute 44 9415676691488 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((1062837/1245191),(.exclude (rewindRoute 38 69827855392 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((4527155/5303892),(.exclude (rewindRoute 44 16562502272032 (.cut false (.lin 0 2 4) .emptyL)))),
  ((3464318/4058701),(.exclude (rewindRoute 44 7766409249824 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2401481/2813510),(.exclude (rewindRoute 43 3368362738720 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((3740125/4381829),(.exclude (rewindRoute 43 5567385994272 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((5078769/5950148),(.exclude (rewindRoute 44 9965432505376 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((6417413/7518467),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((14173470/16605253),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((7756057/9086786),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((16850758/19741891),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((25945459/30396996),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((35040160/41052101),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((44134861/51707206),(.exclude (rewindRoute 44 1169339483168 (.probe [false,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (1849867/2167254) (44134861/51707206)=true:=by decide +kernel
theorem locusSegment9 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((1849867/2167254):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((44134861/51707206):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (1849867/2167254) (44134861/51707206) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
