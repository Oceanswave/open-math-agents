import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((7772965203/9106595192),(.exclude (rewindRoute 67 69249672307857720352 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((5909647592/6923582821),(.exclude (rewindRoute 66 32356184160438617120 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((9955977573/11664153271),(.exclude (rewindRoute 66 50802928234148168736 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((14002307554/16404723721),(.exclude (rewindRoute 67 87696416381567271968 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((4046329981/4740570450),(.exclude (rewindRoute 67 13909440086729065504 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((18368332294/21519839879),(.exclude (rewindRoute 68 281387229155517563936 (.cut false (.lin 0 2 4) .emptyL)))),
  ((14322002313/16779269429),(.exclude (rewindRoute 68 133813276565841151008 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((10275672332/12038698979),(.exclude (rewindRoute 67 60026300271002944544 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((16505014683/19336827508),(.exclude (rewindRoute 67 96919788418422047776 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((22734357034/26634956037),(.exclude (rewindRoute 68 170706764713260254240 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((6229342351/7298128529),(.exclude (rewindRoute 68 23132812123583841312 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((27100381774/31750072195),(.exclude (rewindRoute 69 558088390261160838176 (.cut false (.lin 0 2 4) .emptyL)))),
  ((20871039423/24451943666),(.exclude (rewindRoute 69 262940485081808012320 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((14641697072/17153815137),(.exclude (rewindRoute 68 115366532492131599392 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((23054051793/27009501745),(.exclude (rewindRoute 68 189153508786969805856 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((31466406514/36865188353),(.exclude (rewindRoute 69 336727461376646218784 (.probe [true,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (9636282814/11289607563) (31466406514/36865188353)=true:=by decide +kernel
theorem locusSegment21 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((9636282814/11289607563):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((31466406514/36865188353):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (9636282814/11289607563) (31466406514/36865188353) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
