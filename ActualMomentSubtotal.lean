import ActualMomentGroup0
import ActualMomentGroup1
import ActualMomentGroup2
import ActualMomentGroup3
import ActualMomentGroup4
import ActualMomentGroup5
import ActualMomentGroup6
import ActualMomentGroup7
import ActualMomentGroup8
import ActualMomentGroup9
import ActualMomentGroup10
import ActualMomentGroup11
import ActualMomentGroup12
import ActualMomentGroup13
import ActualMomentGroup14
import ActualMomentGroup15
namespace FourthKernel.Moments
open FourthKernel.Tail
def certifiedResidues:List ℕ:=[0,1,2,3,4,5,6,7,8,9,10,11]++[12,13,14,15,16,17,18,19,20,21,22,23]++[24,25,26,27,28,29,30,31,32,33,34,35]++[36,37,38,39,40,41,42,43,44,45,46,47]++[48,49,50,51,52,53,54,55,56,57,58,59]++[60,61,62,63,64,65,66,67,90,91,92,93]++[94,95,96,97,98,99,100,101,102,103,104,105]++[106,107,108,109,110,111,112,113,114,115,116,117]++[118,119,120,121,122,123,124,125,126,127,128,129]++[130,131,132,133,134,135,136,137,138,139,140,141]++[142,143,144,154,155,156,157,158,159,160,161,162]++[163,164,165,166,167,168,169,170,171,172,173,174]++[175,176,177,178,179,180,181,182,183,184,185,186]++[187,188,189,190,191,192,193,194,195,196,197,198]++[199,200,201,202,203,204,205,206,207,208,209,210]++[211,212,235,236,237,238,239]
theorem distinct_residues:certifiedResidues.Nodup ∧ certifiedResidues.length=187:=by decide +kernel
theorem actual_subtotal:(certifiedResidues.map valueMoment).sum=77237877889077124750:=by
  simp only [certifiedResidues,List.map_append,List.sum_append]
  rw [show (([0,1,2,3,4,5,6,7,8,9,10,11]:List ℕ).map valueMoment).sum=3069767704043859 from ActualMomentGroup0.subtotal,show (([12,13,14,15,16,17,18,19,20,21,22,23]:List ℕ).map valueMoment).sum=3036845274991736 from ActualMomentGroup1.subtotal,show (([24,25,26,27,28,29,30,31,32,33,34,35]:List ℕ).map valueMoment).sum=2118388666342469 from ActualMomentGroup2.subtotal,show (([36,37,38,39,40,41,42,43,44,45,46,47]:List ℕ).map valueMoment).sum=166113275557662398 from ActualMomentGroup3.subtotal,show (([48,49,50,51,52,53,54,55,56,57,58,59]:List ℕ).map valueMoment).sum=4877416366623263955 from ActualMomentGroup4.subtotal,show (([60,61,62,63,64,65,66,67,90,91,92,93]:List ℕ).map valueMoment).sum=26971653455738977336 from ActualMomentGroup5.subtotal,show (([94,95,96,97,98,99,100,101,102,103,104,105]:List ℕ).map valueMoment).sum=6615619862162615 from ActualMomentGroup6.subtotal,show (([106,107,108,109,110,111,112,113,114,115,116,117]:List ℕ).map valueMoment).sum=2947939768309775 from ActualMomentGroup7.subtotal,show (([118,119,120,121,122,123,124,125,126,127,128,129]:List ℕ).map valueMoment).sum=228125494744937339 from ActualMomentGroup8.subtotal,show (([130,131,132,133,134,135,136,137,138,139,140,141]:List ℕ).map valueMoment).sum=6232215542109236025 from ActualMomentGroup9.subtotal,show (([142,143,144,154,155,156,157,158,159,160,161,162]:List ℕ).map valueMoment).sum=6721479192427296407 from ActualMomentGroup10.subtotal,show (([163,164,165,166,167,168,169,170,171,172,173,174]:List ℕ).map valueMoment).sum=6073452429403246 from ActualMomentGroup11.subtotal,show (([175,176,177,178,179,180,181,182,183,184,185,186]:List ℕ).map valueMoment).sum=20511537721073346 from ActualMomentGroup12.subtotal,show (([187,188,189,190,191,192,193,194,195,196,197,198]:List ℕ).map valueMoment).sum=1000036733185152496 from ActualMomentGroup13.subtotal,show (([199,200,201,202,203,204,205,206,207,208,209,210]:List ℕ).map valueMoment).sum=19692248963263698306 from ActualMomentGroup14.subtotal,show (([211,212,235,236,237,238,239]:List ℕ).map valueMoment).sum=11304215314000573442 from ActualMomentGroup15.subtotal]
#print axioms distinct_residues
#print axioms actual_subtotal
end FourthKernel.Moments
