import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((7915/9273),(.exclude (rewindRoute 26 26248224 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((12467/14606),(.exclude (rewindRoute 26 43025440 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((4552/5333),(.exclude (rewindRoute 26 9471008 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((19397/22725),(.exclude (rewindRoute 28 252740640 (.cut false (.lin 0 2 4) .emptyL)))),
  ((14845/17392),(.exclude (rewindRoute 28 118522912 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((10293/12059),(.exclude (rewindRoute 27 51414048 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((16034/18785),(.exclude (rewindRoute 27 84968480 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((21775/25511),(.exclude (rewindRoute 28 152077344 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((27516/32237),(.exclude (rewindRoute 28 17859616 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((33257/38963),(.exclude (rewindRoute 28 17859616 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((38998/45689),(.exclude (rewindRoute 28 17859616 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((44739/52415),(.exclude (rewindRoute 28 17859616 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((50480/59141),(.exclude (rewindRoute 33 4312826912 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((5741/6726),(.exclude (rewindRoute 33 17859616 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((24153/28297),(.exclude (rewindRoute 29 504398880 (.cut false (.lin 0 2 4) .emptyL)))),
  ((18412/21571),(.exclude (rewindRoute 29 235963424 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (11278/13213) (18412/21571)=true:=by decide +kernel
theorem locusSegment4 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((11278/13213):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((18412/21571):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (11278/13213) (18412/21571) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
