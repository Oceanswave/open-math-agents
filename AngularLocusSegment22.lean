import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((8412354721/9855686608),(.exclude (rewindRoute 64 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((19007721812/22268931295),(.exclude (rewindRoute 64 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((10595367091/12413244687),(.exclude (rewindRoute 65 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((12778379461/14970802766),(.exclude (rewindRoute 65 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((14961391831/17528360845),(.exclude (rewindRoute 65 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2183012370/2557558079),(.exclude (rewindRoute 65 4686068049874289696 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((6868731869/8047219945),(.exclude (rewindRoute 66 64637986289430332448 (.probe [true,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((4685719499/5489661866),(.exclude (rewindRoute 66 27744498142011229216 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2502707129/2932103787),(.exclude (rewindRoute 65 9297754068301677600 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((2822401888/3306649495),(.exclude (rewindRoute 65 18521126105156453408 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((319694759/374545708),(.exclude (rewindRoute 65 74382031446901792 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((1653324738/1936990417),(.exclude (rewindRoute 62 4469895267760505888 (.cut false (.lin 0 2 4) .emptyL)))),
  ((1333629979/1562444709),(.exclude (rewindRoute 62 2164052258546811936 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1013935220/1187899001),(.exclude (rewindRoute 61 1011130753939964960 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1708175681/2001252294),(.exclude (rewindRoute 61 1587591506243388448 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((2402416142/2814605587),(.exclude (rewindRoute 62 2740513010850235424 (.probe [true,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (31466406514/36865188353) (2402416142/2814605587)=true:=by decide +kernel
theorem locusSegment22 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((31466406514/36865188353):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((2402416142/2814605587):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (31466406514/36865188353) (2402416142/2814605587) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
