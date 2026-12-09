import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((783159113397/917527974251),(.exclude (rewindRoute 78 193693192998990952563744 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1068931537442/1252331194753),(.exclude (rewindRoute 79 344808920450819599402016 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1354703961487/1587134415255),(.exclude (rewindRoute 80 647040375354476893078560 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((285772424045/334803220502),(.exclude (rewindRoute 79 42577465547162305725472 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1217247854918/1426094569263),(.exclude (rewindRoute 80 1138166489572919995302944 (.cut false (.lin 0 2 4) .emptyL)))),
  ((931475430873/1091291348761),(.exclude (rewindRoute 80 533703579765605407949856 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((645703006828/756488128259),(.exclude (rewindRoute 79 231472124861948114273312 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1005633589611/1178173036016),(.exclude (rewindRoute 79 382587852313776761111584 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1365564172394/1599857943773),(.exclude (rewindRoute 80 684819307217434054788128 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((1725494755177/2021542851530),(.exclude (rewindRoute 80 80356397410119467435040 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((2085425337960/2443227759287),(.exclude (rewindRoute 80 80356397410119467435040 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((359930582783/421684907757),.retain),
  ((74158158738/86881687255),.retain),
  ((10860210907/12723528518),.retain),
  ((23583739425/27630069407),.retain),
  ((36307267943/42536610296),.retain)]
private theorem run:chainCheck locusLower locusUpper tiles (497386689352/582724753749) (36307267943/42536610296)=true:=by decide +kernel
theorem locusSegment18 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((497386689352/582724753749):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((36307267943/42536610296):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (497386689352/582724753749) (36307267943/42536610296) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
