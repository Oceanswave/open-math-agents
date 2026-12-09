import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((168494/197403),(.exclude (rewindRoute 36 32246891552 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((128103/150082),(.exclude (rewindRoute 35 15067022368 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((215815/252843),(.exclude (rewindRoute 35 23656956960 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((303527/355604),(.exclude (rewindRoute 36 40836826144 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((87712/102761),(.exclude (rewindRoute 36 6477087776 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((310457/363723),(.exclude (rewindRoute 36 62311662624 (.cut false (.lin 0 2 4) .emptyL)))),
  ((222745/260962),(.exclude (rewindRoute 36 27951924256 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((357778/419163),(.exclude (rewindRoute 36 45131793440 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((492811/577364),(.exclude (rewindRoute 37 79491531808 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((135033/158201),(.exclude (rewindRoute 37 10772055072 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((587453/688244),(.exclude (rewindRoute 38 259880158240 (.cut false (.lin 0 2 4) .emptyL)))),
  ((452420/530043),(.exclude (rewindRoute 38 122441204768 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((317387/371842),(.exclude (rewindRoute 37 53721728032 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((499741/585483),(.exclude (rewindRoute 37 88081466400 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((182354/213641),(.exclude (rewindRoute 33 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4))))),
  ((412029/482722),(.exclude (rewindRoute 33 2182120480 (.probe [false,false] (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (208885/244724) (412029/482722)=true:=by decide +kernel
theorem locusSegment27 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((208885/244724):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((412029/482722):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (208885/244724) (412029/482722) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
