import SixteenQuartic45693040x65536
import SixteenQuartic45758576x65536
import SixteenQuartic45824112x65536
import SixteenQuartic45889648x65536
import SixteenQuartic45955184x65536
import SixteenQuartic46020720x65536
import SixteenQuartic46086256x65536
import SixteenQuartic46151792x65536
import SixteenBandsTo731088641
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo739477249 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<739477249) : Excludes 3274878739 p := by
  by_cases hd : p<731088641
  · exact sixteenTo731088641 pr md lo hd
  by_cases h732137217 : p<732137217
  · exact Direction.sixteenFrom45693040 pr md (by omega) h732137217
  by_cases h733185793 : p<733185793
  · exact Direction.sixteenFrom45758576 pr md (by omega) h733185793
  by_cases h734234369 : p<734234369
  · exact Direction.sixteenFrom45824112 pr md (by omega) h734234369
  by_cases h735282945 : p<735282945
  · exact Direction.sixteenFrom45889648 pr md (by omega) h735282945
  by_cases h736331521 : p<736331521
  · exact Direction.sixteenFrom45955184 pr md (by omega) h736331521
  by_cases h737380097 : p<737380097
  · exact Direction.sixteenFrom46020720 pr md (by omega) h737380097
  by_cases h738428673 : p<738428673
  · exact Direction.sixteenFrom46086256 pr md (by omega) h738428673
  exact Direction.sixteenFrom46151792 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
