import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((3096656603/3627958880),(.exclude (rewindRoute 62 434670001636541472 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((3790897064/4441312173),(.exclude (rewindRoute 62 434670001636541472 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((694240461/813353293),(.exclude (rewindRoute 62 434670001636541472 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((3151507546/3692220757),(.exclude (rewindRoute 63 8793350910036182048 (.cut false (.lin 0 2 4) .emptyL)))),
  ((2457267085/2878867464),(.exclude (rewindRoute 63 4181664891608794144 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1763026624/2065514171),(.exclude (rewindRoute 62 1875821882395100192 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2831812787/3317675049),(.exclude (rewindRoute 62 3028743387001947168 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((3900598950/4569835927),(.exclude (rewindRoute 63 5334586396215641120 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((1068786163/1252160878),(.exclude (rewindRoute 60 722900377788253216 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1443331865/1690968463),(.exclude (rewindRoute 60 146439625484829728 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1817877567/2129776048),(.exclude (rewindRoute 60 146439625484829728 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((374545702/438807585),(.exclude (rewindRoute 60 146439625484829728 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((803942347/941877047),(.exclude (rewindRoute 60 867015565864109088 (.probe [true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((429396645/503069462),(.exclude (rewindRoute 60 290554813560685600 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((484247588/567331339),(.exclude (rewindRoute 60 578785189712397344 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((54850943/64261877),(.exclude (rewindRoute 60 2324437408973856 (.cut true (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (2402416142/2814605587) (54850943/64261877)=true:=by decide +kernel
theorem locusSegment23 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((2402416142/2814605587):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((54850943/64261877):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (2402416142/2814605587) (54850943/64261877) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
