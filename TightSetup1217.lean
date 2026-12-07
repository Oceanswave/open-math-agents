import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor1217 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩, ⟨337,35979553⟩, ⟨353,12280447⟩, ⟨401,37850836⟩, ⟨409,61375292⟩, ⟨433,37219735⟩, ⟨449,64726166⟩, ⟨457,30275086⟩, ⟨521,7970573⟩, ⟨569,117638182⟩, ⟨577,41787885⟩, ⟨593,165369709⟩, ⟨601,35876153⟩, ⟨617,192585305⟩, ⟨641,148549504⟩, ⟨673,143276925⟩, ⟨761,111519358⟩, ⟨769,178618110⟩, ⟨809,208395403⟩, ⟨857,311671858⟩, ⟨881,19800256⟩, ⟨929,447880861⟩, ⟨937,54386358⟩, ⟨953,408870199⟩, ⟨977,561203894⟩, ⟨1009,774624188⟩, ⟨1033,239771465⟩, ⟨1049,503631655⟩, ⟨1097,32470589⟩, ⟨1129,1082183320⟩, ⟨1153,478878826⟩, ⟨1193,112848780⟩, ⟨1201,1515860508⟩]
def middle1217 : RootData := ⟨1217,336311035⟩
private def ws : Array ℕ:=#[0,3,0,5,3,0,7,3,5,0,3,0,0,3,0,11,3,0,5,3,7,13,3,5,0,3,11,7,3,0,0,3,0,5,3,0,17,3,5,0,3,7,0,3,0,19,3,13,5,3,0,0,3,5,0,3,0,0,3,11,13,3,7,5,3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3,23,7,3,11,5,3,0,0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7,3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3,5,0,3,0,7,3,29,23,3,0,5,3,19,0,3,5,0,3,7,11,3,0,0,3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 152,let z:=8*i.val+1;let w:=ws[i.val]!; z∈asFor1217.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup1217 {a : ℕ} (less : a<1217) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor1217,A.p=a := by
  let i : Fin 152:=⟨a/8,by omega⟩
  have eq : 8*i.val+1=a:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with mem|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp mem
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with e|e <;> omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
