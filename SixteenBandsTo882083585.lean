import SixteenQuartic54605936x65536
import SixteenQuartic54671472x65536
import SixteenQuartic54737008x65536
import SixteenQuartic54802544x65536
import SixteenQuartic54868080x65536
import SixteenQuartic54933616x65536
import SixteenQuartic54999152x65536
import SixteenQuartic55064688x65536
import SixteenBandsTo873694977
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo882083585 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<882083585) : Excludes 3274878739 p := by
  by_cases hd : p<873694977
  · exact sixteenTo873694977 pr md lo hd
  by_cases h874743553 : p<874743553
  · exact Direction.sixteenFrom54605936 pr md (by omega) h874743553
  by_cases h875792129 : p<875792129
  · exact Direction.sixteenFrom54671472 pr md (by omega) h875792129
  by_cases h876840705 : p<876840705
  · exact Direction.sixteenFrom54737008 pr md (by omega) h876840705
  by_cases h877889281 : p<877889281
  · exact Direction.sixteenFrom54802544 pr md (by omega) h877889281
  by_cases h878937857 : p<878937857
  · exact Direction.sixteenFrom54868080 pr md (by omega) h878937857
  by_cases h879986433 : p<879986433
  · exact Direction.sixteenFrom54933616 pr md (by omega) h879986433
  by_cases h881035009 : p<881035009
  · exact Direction.sixteenFrom54999152 pr md (by omega) h881035009
  exact Direction.sixteenFrom55064688 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
