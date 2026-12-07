import SixteenQuartic20002928x65536
import SixteenQuartic20068464x65536
import SixteenQuartic20134000x65536
import SixteenQuartic20199536x65536
import SixteenQuartic20265072x65536
import SixteenQuartic20330608x65536
import SixteenQuartic20396144x65536
import SixteenQuartic20461680x65536
import SixteenBandsTo320046849
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo328435457 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<328435457) : Excludes 3274878739 p := by
  by_cases hd : p<320046849
  · exact sixteenTo320046849 pr md lo hd
  by_cases h321095425 : p<321095425
  · exact Direction.sixteenFrom20002928 pr md (by omega) h321095425
  by_cases h322144001 : p<322144001
  · exact Direction.sixteenFrom20068464 pr md (by omega) h322144001
  by_cases h323192577 : p<323192577
  · exact Direction.sixteenFrom20134000 pr md (by omega) h323192577
  by_cases h324241153 : p<324241153
  · exact Direction.sixteenFrom20199536 pr md (by omega) h324241153
  by_cases h325289729 : p<325289729
  · exact Direction.sixteenFrom20265072 pr md (by omega) h325289729
  by_cases h326338305 : p<326338305
  · exact Direction.sixteenFrom20330608 pr md (by omega) h326338305
  by_cases h327386881 : p<327386881
  · exact Direction.sixteenFrom20396144 pr md (by omega) h327386881
  exact Direction.sixteenFrom20461680 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
