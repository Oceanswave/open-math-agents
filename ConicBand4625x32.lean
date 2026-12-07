import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve74017a0 : Chart := ⟨74017,19434223,5273928,581693626706724993191,6037227444040636311,2556982302243616584939668,58979043275848342860,612126181791111971,-104588861,-27115434841845109812553421476801,346527877,89839912012010692669996713067198,295413,13,12⟩
private def box74017a0 := curve74017a0.asBox
private theorem pass74017a0 : window curve74017a0 box74017a0 qs29 0 13=true := by decide +kernel
private theorem no74017a0 {u v:ℤ} : ¬ Parameters curve74017a0 u v := by
  apply misses (b:=box74017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74017a0
private def shape74017o0 : Shape 74017:=primeShape curve74017a0 (by
  constructor
  · change Nat.Prime 74017;norm_num
  · decide +kernel) no74017a0
theorem viaConic74017 : PowerfulEuclid.Cube.Primitive.SquareGoal 74017:=squareGoal (by decide +kernel) (clearNorm 74017 74017 (by norm_num) (by decide) (by decide) [shape74017o0] (by decide +kernel))
private def curve74161a0 : Chart := ⟨74161,15895359,12458420,260,9,1007439,-29,-1,0,1,1,-112381,294982,65,3⟩
private def box74161a0 := curve74161a0.asBox
private theorem pass74161a0 : window curve74161a0 box74161a0 qs29 0 4=true := by decide +kernel
private theorem no74161a0 {u v:ℤ} : ¬ Parameters curve74161a0 u v := by
  apply misses (b:=box74161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74161a0
private def shape74161o0 : Shape 74161:=primeShape curve74161a0 (by
  constructor
  · change Nat.Prime 74161;norm_num
  · decide +kernel) no74161a0
theorem viaConic74161 : PowerfulEuclid.Cube.Primitive.SquareGoal 74161:=squareGoal (by decide +kernel) (clearNorm 74161 74161 (by norm_num) (by decide) (by decide) [shape74161o0] (by decide +kernel))
private def curve74177a0 : Chart := ⟨74177,19840007,3809572,2196,121,9662389,-853,-47,0,1,1,-3753196,294935,18,8⟩
private def box74177a0 := curve74177a0.asBox
private theorem pass74177a0 : window curve74177a0 box74177a0 qs29 0 9=true := by decide +kernel
private theorem no74177a0 {u v:ℤ} : ¬ Parameters curve74177a0 u v := by
  apply misses (b:=box74177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74177a0
private def shape74177o0 : Shape 74177:=primeShape curve74177a0 (by
  constructor
  · change Nat.Prime 74177;norm_num
  · decide +kernel) no74177a0
theorem viaConic74177 : PowerfulEuclid.Cube.Primitive.SquareGoal 74177:=squareGoal (by decide +kernel) (clearNorm 74177 74177 (by norm_num) (by decide) (by decide) [shape74177o0] (by decide +kernel))
private def curve74209a0 : Chart := ⟨74209,19940048,3325905,1430138795283,40151694562,6353676870772750,116692434275,3276184797,4203,2178958836064363187,37937,19667656760355400006,294839,32,4⟩
private def box74209a0 := curve74209a0.asBox
private theorem pass74209a0 : window curve74209a0 box74209a0 qs29 0 5=true := by decide +kernel
private theorem no74209a0 {u v:ℤ} : ¬ Parameters curve74209a0 u v := by
  apply misses (b:=box74209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74209a0
private def shape74209o0 : Shape 74209:=primeShape curve74209a0 (by
  constructor
  · change Nat.Prime 74209;norm_num
  · decide +kernel) no74209a0
theorem viaConic74209 : PowerfulEuclid.Cube.Primitive.SquareGoal 74209:=squareGoal (by decide +kernel) (clearNorm 74209 74209 (by norm_num) (by decide) (by decide) [shape74209o0] (by decide +kernel))
private def curve74257a0 : Chart := ⟨74257,12294567,16071848,28574816368803478573,944466488476711317,95709465679729819048512,-8988630722382501442,-297095889786743981,24559537,-739409723630935319266124336644,-97029127,2921239108832586063078401073197,294696,27,8⟩
private def box74257a0 := curve74257a0.asBox
private theorem pass74257a0 : window curve74257a0 box74257a0 qs29 0 9=true := by decide +kernel
private theorem no74257a0 {u v:ℤ} : ¬ Parameters curve74257a0 u v := by
  apply misses (b:=box74257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74257a0
private def shape74257o0 : Shape 74257:=primeShape curve74257a0 (by
  constructor
  · change Nat.Prime 74257;norm_num
  · decide +kernel) no74257a0
theorem viaConic74257 : PowerfulEuclid.Cube.Primitive.SquareGoal 74257:=squareGoal (by decide +kernel) (clearNorm 74257 74257 (by norm_num) (by decide) (by decide) [shape74257o0] (by decide +kernel))
private def curve74353a0 : Chart := ⟨74353,14101271,14567256,840915868506121,63354184539625,2891852321016062844,218526850244816,16463704534281,-53689,-40347226287877930619588,-1010967,-759740623192406040058355,294411,47,5⟩
private def box74353a0 := curve74353a0.asBox
private theorem pass74353a0 : window curve74353a0 box74353a0 qs29 0 6=true := by decide +kernel
private theorem no74353a0 {u v:ℤ} : ¬ Parameters curve74353a0 u v := by
  apply misses (b:=box74353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74353a0
private def shape74353o0 : Shape 74353:=primeShape curve74353a0 (by
  constructor
  · change Nat.Prime 74353;norm_num
  · decide +kernel) no74353a0
theorem viaConic74353 : PowerfulEuclid.Cube.Primitive.SquareGoal 74353:=squareGoal (by decide +kernel) (clearNorm 74353 74353 (by norm_num) (by decide) (by decide) [shape74353o0] (by decide +kernel))
private def curve74449a0 : Chart := ⟨74449,18555768,8266105,112647033735301927,32257480121644932,395068795265788459200,34281752703916379,9816884827879627,-1018091,-122405965507089785983267260,8593549,1033209862848690267615292129,294126,34,7⟩
private def box74449a0 := curve74449a0.asBox
private theorem pass74449a0 : window curve74449a0 box74449a0 qs29 0 8=true := by decide +kernel
private theorem no74449a0 {u v:ℤ} : ¬ Parameters curve74449a0 u v := by
  apply misses (b:=box74449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74449a0
private def shape74449o0 : Shape 74449:=primeShape curve74449a0 (by
  constructor
  · change Nat.Prime 74449;norm_num
  · decide +kernel) no74449a0
theorem viaConic74449 : PowerfulEuclid.Cube.Primitive.SquareGoal 74449:=squareGoal (by decide +kernel) (clearNorm 74449 74449 (by norm_num) (by decide) (by decide) [shape74449o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,101,3,5,7,3,13,11,3,0,0,3,0,5,3,0,17,3,5,13,3,0,31,3,47,7,3,0,5,3,23]
private def accepted : List ℕ:=[74017,74161,74177,74209,74257,74353,74449]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4625+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4625 {b : ℕ} (lo : 74001≤b) (hi : b<74513) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4625,by omega⟩
  have eq : 16*(4625+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic74017
  · exact viaConic74161
  · exact viaConic74177
  · exact viaConic74209
  · exact viaConic74257
  · exact viaConic74353
  · exact viaConic74449
#print axioms conicRange4625
end PrimeQuartic191889.AllSmall
