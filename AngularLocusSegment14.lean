import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((255432917/299258277),(.exclude (rewindRoute 55 29346035173196832 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((155141930/181760077),(.exclude (rewindRoute 55 11331636663714848 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((520276733/609542108),(.exclude (rewindRoute 57 128425226975347744 (.cut false (.lin 0 2 4) .emptyL)))),
  ((365134803/427782031),(.exclude (rewindRoute 57 56367632937419808 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((575127676/673803985),(.exclude (rewindRoute 57 92396429956383776 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((209992873/246021954),(.exclude (rewindRoute 57 20338835918455840 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((894822435/1048349693),(.exclude (rewindRoute 59 542756392693433376 (.cut false (.lin 0 2 4) .emptyL)))),
  ((684829562/802327739),(.exclude (rewindRoute 59 254526016541721632 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((474836689/556305785),(.exclude (rewindRoute 58 110410828465865760 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((739680505/866589616),(.exclude (rewindRoute 58 182468422503793696 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1004524321/1176873447),(.exclude (rewindRoute 59 326583610579649568 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((1269368137/1487157278),(.exclude (rewindRoute 59 38353234427937824 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1534211953/1797441109),(.exclude (rewindRoute 59 38353234427937824 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1799055769/2107724940),(.exclude (rewindRoute 59 38353234427937824 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((2063899585/2418008771),(.exclude (rewindRoute 59 38353234427937824 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((2328743401/2728292602),(.exclude (rewindRoute 64 9261725271282713632 (.probe [] (.lin 2 0 3) (.lin 1 0 4)))))]
private theorem run:chainCheck locusLower locusUpper tiles (100290987/117498200) (2328743401/2728292602)=true:=by decide +kernel
theorem locusSegment14 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((100290987/117498200):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((2328743401/2728292602):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (100290987/117498200) (2328743401/2728292602) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
