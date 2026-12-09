import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((64261842/75287431),(.exclude (rewindRoute 55 4576237222659104 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((137934583/161600416),(.exclude (rewindRoute 55 27094235359511584 (.probe [true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((73672741/86312985),(.exclude (rewindRoute 55 9079836850029600 (.probe [false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((83083640/97338539),(.exclude (rewindRoute 55 18087036104770592 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((9410899/11025554),(.exclude (rewindRoute 55 72637595288608 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((48668946/57019217),(.exclude (rewindRoute 52 4365130990126112 (.cut false (.lin 0 2 4) .emptyL)))),
  ((39258047/45993663),(.exclude (rewindRoute 52 2113331176440864 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((29847148/34968109),(.exclude (rewindRoute 51 987431269598240 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((50283397/58910664),(.exclude (rewindRoute 51 1550381223019552 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((20436249/23942555),(.exclude (rewindRoute 50 424481316176928 (.probe [false,true] (.lin 2 0 3) (.lin 1 0 4))))),
  ((31461599/36859556),(.exclude (rewindRoute 50 705956292887584 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((11025350/12917001),(.exclude (rewindRoute 50 143006339466272 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((12639801/14808448),(.exclude (rewindRoute 49 283743827821600 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((14254252/16699895),(.exclude (rewindRoute 50 565218804532256 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((1614451/1891447),(.exclude (rewindRoute 50 2268851110944 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((8348062/9780363),(.exclude (rewindRoute 47 136409269699616 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (247636469/290124170) (8348062/9780363)=true:=by decide +kernel
theorem locusSegment25 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((247636469/290124170):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((8348062/9780363):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (247636469/290124170) (8348062/9780363) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
