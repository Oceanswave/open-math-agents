import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((901273/1055907),(.exclude (rewindRoute 39 310346023968 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((1136689/1331714),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((2508794/2939235),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1372105/1607521),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((2979626/3490849),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((4587147/5374177),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((6194668/7257505),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((7802189/9140833),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((9409710/11024161),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((11017231/12907489),(.exclude (rewindRoute 39 35468117024 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((12624752/14790817),(.exclude (rewindRoute 49 283709468083232 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((14232273/16674145),(.exclude (rewindRoute 50 565184444793888 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1607521/1883328),(.exclude (rewindRoute 50 2234491372576 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((8273021/9692447),(.exclude (rewindRoute 47 136374909961248 (.cut false (.lin 0 2 4) .emptyL)))),
  ((6665500/7809119),(.exclude (rewindRoute 47 66006165783584 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((5057979/5925791),(.exclude (rewindRoute 46 30821793694752 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (665857/780100) (5057979/5925791)=true:=by decide +kernel
theorem locusSegment7 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((665857/780100):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((5057979/5925791):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (665857/780100) (5057979/5925791) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
