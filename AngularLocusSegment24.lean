import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((283665614/332334939),(.exclude (rewindRoute 57 139684226043773984 (.cut false (.lin 0 2 4) .emptyL)))),
  ((228814671/268073062),(.exclude (rewindRoute 57 67626632005846048 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((173963728/203811185),(.exclude (rewindRoute 56 31597834986882080 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((293076513/343360493),(.exclude (rewindRoute 56 49612233496364064 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((412189298/482909801),(.exclude (rewindRoute 57 85641030515328032 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((531302083/622459109),(.exclude (rewindRoute 57 13583436477400096 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((650414868/762008417),(.exclude (rewindRoute 57 13583436477400096 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((769527653/901557725),(.exclude (rewindRoute 57 13583436477400096 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((888640438/1041107033),(.exclude (rewindRoute 57 13583436477400096 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1007753223/1180656341),(.exclude (rewindRoute 62 2319426445691094048 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((119112785/139549308),(.exclude (rewindRoute 62 13583436477400096 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((540712982/633484663),(.exclude (rewindRoute 58 274792214864888864 (.cut false (.lin 0 2 4) .emptyL)))),
  ((421600197/493935355),(.exclude (rewindRoute 58 130677026789032992 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((302487412/354386047),(.exclude (rewindRoute 57 58619432751105056 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((183374627/214836739),(.exclude (rewindRoute 55 22590635732141088 (.probe [true,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((247636469/290124170),(.exclude (rewindRoute 55 4576237222659104 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (54850943/64261877) (247636469/290124170)=true:=by decide +kernel
theorem locusSegment24 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((54850943/64261877):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((247636469/290124170):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (54850943/64261877) (247636469/290124170) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
