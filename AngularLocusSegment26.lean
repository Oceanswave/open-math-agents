import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((6733611/7888916),(.exclude (rewindRoute 47 66040525521952 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((5119160/5997469),(.exclude (rewindRoute 46 30856153433120 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((3504709/4106022),(.exclude (rewindRoute 45 13263967388704 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((5394967/6320597),(.exclude (rewindRoute 45 22060060410912 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1890258/2214575),(.exclude (rewindRoute 45 4467874366496 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2166065/2537703),(.exclude (rewindRoute 44 8865920877600 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2441872/2860831),(.exclude (rewindRoute 45 17662013899808 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((275807/323128),(.exclude (rewindRoute 45 69827855392 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((1419426/1662961),(.exclude (rewindRoute 40 963181052960 (.probe [true,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1143619/1339833),(.exclude (rewindRoute 42 2062692680736 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((867812/1016705),(.exclude (rewindRoute 41 963181052960 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((592005/693577),(.exclude (rewindRoute 40 413425239072 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((316198/370449),(.exclude (rewindRoute 39 138547332128 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((356589/417770),(.exclude (rewindRoute 39 275986285600 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((40391/47321),(.exclude (rewindRoute 39 1108378656 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((208885/244724),(.exclude (rewindRoute 36 66606629920 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (8348062/9780363) (208885/244724)=true:=by decide +kernel
theorem locusSegment26 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((8348062/9780363):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((208885/244724):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (8348062/9780363) (208885/244724) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
