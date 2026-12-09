import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((68315/80036),(.exclude (rewindRoute 32 4094723104 (.cut false (.lin 0 2 4) .emptyL)))),
  ((53266/62405),(.exclude (rewindRoute 32 1947239456 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((38217/44774),(.exclude (rewindRoute 31 873497632 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((61385/71917),(.exclude (rewindRoute 31 1410368544 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((84553/99060),(.exclude (rewindRoute 32 2484110368 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((107721/126203),(.exclude (rewindRoute 32 336626720 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((130889/153346),(.exclude (rewindRoute 32 336626720 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((23168/27143),(.exclude (rewindRoute 32 336626720 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((54455/63798),(.exclude (rewindRoute 29 68191264 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((31287/36655),(.exclude (rewindRoute 29 68191264 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((39406/46167),(.exclude (rewindRoute 29 68191264 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((8119/9512),(.exclude (rewindRoute 29 68191264 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((17427/20417),(.exclude (rewindRoute 29 403735584 (.probe [true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((9308/10905),(.exclude (rewindRoute 29 135300128 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((10497/12298),(.exclude (rewindRoute 29 269517856 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1189/1393),(.exclude (rewindRoute 29 1082400 (.cut true (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (15049/17631) (1189/1393)=true:=by decide +kernel
theorem locusSegment29 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((15049/17631):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((1189/1393):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (15049/17631) (1189/1393) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
