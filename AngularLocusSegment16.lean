import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((10485665205/12284720933),(.exclude (rewindRoute 64 1227303536053748768 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((12029288057/14093187596),(.exclude (rewindRoute 64 1227303536053748768 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((1543622852/1808466663),(.exclude (rewindRoute 64 1227303536053748768 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((6494186167/7608412360),(.exclude (rewindRoute 65 34662027169652311072 (.cut false (.lin 0 2 4) .emptyL)))),
  ((4950563315/5799945697),(.exclude (rewindRoute 65 16215283095942759456 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((3406940463/3991479034),(.exclude (rewindRoute 64 6991911059087983648 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((8677198537/10165970439),(.exclude (rewindRoute 65 30050341151224923168 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((5270258074/6174491405),(.exclude (rewindRoute 65 11603597077515371552 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((12403833759/14531995181),(.exclude (rewindRoute 66 57720457261789250592 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((7133575685/8357503776),(.exclude (rewindRoute 65 20826969114370147360 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((16130468981/18898019923),(.exclude (rewindRoute 65 2380225040660595744 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((25127362277/29438536070),(.exclude (rewindRoute 68 186847665777756111904 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((34124255573/39979052217),(.exclude (rewindRoute 69 334421618367432524832 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((43121148869/50519568364),(.exclude (rewindRoute 70 629569523546785350688 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((8996893296/10540516147),(.exclude (rewindRoute 69 39273713188079698976 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((37850890795/44345076959),(.exclude (rewindRoute 70 1109184869463233692704 (.cut false (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (8942042353/10476254270) (37850890795/44345076959)=true:=by decide +kernel
theorem locusSegment16 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((8942042353/10476254270):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((37850890795/44345076959):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (8942042353/10476254270) (37850890795/44345076959) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
