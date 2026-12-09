import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((12671/14845),(.exclude (rewindRoute 28 101745696 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((32272/37809),(.exclude (rewindRoute 29 437290016 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((19601/22964),(.exclude (rewindRoute 29 168854560 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((46132/54047),(.exclude (rewindRoute 29 303072288 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((72663/85130),(.exclude (rewindRoute 31 1376814112 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((26531/31083),(.exclude (rewindRoute 31 303072288 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((113054/132451),(.exclude (rewindRoute 33 8087700512 (.cut false (.lin 0 2 4) .emptyL)))),
  ((86523/101368),(.exclude (rewindRoute 33 3792733216 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((59992/70285),(.exclude (rewindRoute 32 1645249568 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((93453/109487),(.exclude (rewindRoute 32 2718991392 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((126914/148689),(.exclude (rewindRoute 33 4866475040 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((160375/187891),(.exclude (rewindRoute 34 9161442336 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((193836/227093),(.exclude (rewindRoute 34 571507744 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((227297/266295),(.exclude (rewindRoute 33 571507744 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((260758/305497),(.exclude (rewindRoute 33 571507744 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((33461/39202),(.exclude (rewindRoute 33 571507744 (.probe [false,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (18412/21571) (33461/39202)=true:=by decide +kernel
theorem locusSegment5 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((18412/21571):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((33461/39202):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (18412/21571) (33461/39202) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
