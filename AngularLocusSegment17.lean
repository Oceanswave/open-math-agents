import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((28853997499/33804560812),(.exclude (rewindRoute 70 518889059104528040992 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((19857104203/23264044665),(.exclude (rewindRoute 69 223741153925175215136 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((30717315110/35987573183),(.exclude (rewindRoute 69 371315106514851628064 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((41577526017/48711101701),(.exclude (rewindRoute 70 666463011694204453920 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((52437736924/61434630219),(.exclude (rewindRoute 70 76167201335498802208 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((115735684755/135592788956),(.exclude (rewindRoute 70 76167201335498802208 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((63297947831/74158158737),(.exclude (rewindRoute 70 76167201335498802208 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((200754054400/235198004729),(.exclude (rewindRoute 70 76167201335498802208 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((338210160969/396237850721),(.exclude (rewindRoute 76 52022198512901596152864 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((137456106569/161039845992),(.exclude (rewindRoute 76 14243266649944434443296 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((486526478445/570001225231),(.exclude (rewindRoute 77 137024795204555209999392 (.cut false (.lin 0 2 4) .emptyL)))),
  ((349070371876/408961379239),(.exclude (rewindRoute 77 61466931478640886580256 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((560684637183/656882912486),(.exclude (rewindRoute 77 99245863341598048289824 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((211614265307/247921533247),(.exclude (rewindRoute 77 23687999615683724870688 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((709000954659/830646286996),(.exclude (rewindRoute 78 269251056724905275982880 (.cut false (.lin 0 2 4) .emptyL)))),
  ((497386689352/582724753749),(.exclude (rewindRoute 78 118135329273076629144608 (.probe [] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (37850890795/44345076959) (497386689352/582724753749)=true:=by decide +kernel
theorem locusSegment17 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((37850890795/44345076959):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((497386689352/582724753749):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (37850890795/44345076959) (497386689352/582724753749) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
