import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((1393/1632),(.exclude (rewindRoute 24 2130976 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2990/3503),(.exclude (rewindRoute 24 12616736 (.probe [true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1597/1871),(.exclude (rewindRoute 24 4228128 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1801/2110),(.exclude (rewindRoute 24 8422432 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((204/239),(.exclude (rewindRoute 24 33824 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((1055/1236),(.exclude (rewindRoute 21 2032672 (.cut false (.lin 0 2 4) .emptyL)))),
  ((851/997),(.exclude (rewindRoute 21 984096 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((647/758),(.exclude (rewindRoute 20 459808 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1090/1277),(.exclude (rewindRoute 20 721952 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1533/1796),(.exclude (rewindRoute 21 1246240 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((443/519),(.exclude (rewindRoute 19 197664 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((682/799),(.exclude (rewindRoute 19 328736 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((239/280),(.exclude (rewindRoute 19 66592 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((274/321),(.exclude (rewindRoute 18 132128 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((309/362),(.exclude (rewindRoute 19 263200 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((6993/8192),(.exclude (rewindRoute 19 1056 (.cut true (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (5368/6289) (6993/8192)=true:=by decide +kernel
theorem locusSegment31 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((5368/6289):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((6993/8192):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (5368/6289) (6993/8192) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
