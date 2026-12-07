import WiderConicSearch
import LowValue54577
import LowValue54673
import LowValue54689
import LowValue54721
import LowValue54833
import LowValue54881
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape54913o0 : Shape 54913:=badShape 54913 89 5292639 11729224 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve54913a0 : Chart := ⟨54913,7621471,10368216,35304339222818403980617378696604254459,9278043931612407881974323302562336525,45287693758065470501231875691580259785224,10230531763543920341440963804865301415,2688602172861715676613271553204752564,-1548724513522074,-20324716584266858193356220884684690564383758580433427613,-60500222840894345,-793975863228072837095563177129613781422732672697934167439,369548,30,27⟩
private def box54913a0 := curve54913a0.asBox
private theorem pass54913a0 : window curve54913a0 box54913a0 qs29 0 28=true := by decide +kernel
private theorem no54913a0 {u v:ℤ} : ¬ Parameters curve54913a0 u v := by
  apply misses (b:=box54913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass54913a0
private def curve54913a1 : Chart := ⟨54913,7621471,10368216,231809185414180071592438336065740989783840825043026265406712,60919871420053437992162935450646345033286619953522846011925,297360144119585830243876105354850730975334811816088615545938757,45263089741072518555182796689099060862874099271318733905963,11895221503728223702137109595900156566048610472802502226223,2692228701850730821269785217,156317738756678773009516180511937078245135413928799332569262821444641325115314465066994398,-5177530282485061431214664656,-300620755415736035176959733915946686342441539664510712392240091535141419092546217154214111,369548,41,19⟩
private def box54913a1 := curve54913a1.asBox
private theorem pass54913a1 : window curve54913a1 box54913a1 qs29 0 20=true := by decide +kernel
private theorem no54913a1 {u v:ℤ} : ¬ Parameters curve54913a1 u v := by
  apply misses (b:=box54913a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass54913a1
private def shape54913o1 : Shape 54913:=doubleShape curve54913a0 curve54913a1 89 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no54913a0 no54913a1
theorem viaConic54913 : PowerfulEuclid.Cube.Primitive.SquareGoal 54913:=squareGoal (by decide +kernel) (clearNorm 54913 89 (by norm_num) (by decide) (by decide) [shape54913o0,shape54913o1] (by decide +kernel))
private def curve55009a0 : Chart := ⟨55009,9783252,8410985,18847175964812393102239,381879472408459545294,57902225708767307371695840,-229273760690065945082,-4645520524289185013,910571106,-641382627558854894053717608461633,-2019189353,1422264515349122205669031634169108,369065,19,17⟩
private def box55009a0 := curve55009a0.asBox
private theorem pass55009a0 : window curve55009a0 box55009a0 qs29 0 18=true := by decide +kernel
private theorem no55009a0 {u v:ℤ} : ¬ Parameters curve55009a0 u v := by
  apply misses (b:=box55009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55009a0
private def shape55009o0 : Shape 55009:=primeShape curve55009a0 (by
  constructor
  · change Nat.Prime 55009;norm_num
  · decide +kernel) no55009a0
theorem viaConic55009 : PowerfulEuclid.Cube.Primitive.SquareGoal 55009:=squareGoal (by decide +kernel) (clearNorm 55009 55009 (by norm_num) (by decide) (by decide) [shape55009o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,0,7,3,5,101,3,0,0,3,0,127,3,11,5,3,7,0,3,5,0,3,0,7,3,53,13,3,0,5,3]
private def accepted : List ℕ:=[54577,54673,54689,54721,54833,54881,54913,55009]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3409+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3409 {b : ℕ} (lo : 54545≤b) (hi : b<55057) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3409,by omega⟩
  have eq : 16*(3409+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54577
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54673
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54689
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54721
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54833
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54881
  · exact viaConic54913
  · exact viaConic55009
#print axioms conicRange3409
end PrimeQuartic191889.AllSmall
