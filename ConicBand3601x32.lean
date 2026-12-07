import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve57649a0 : Chart := ⟨57649,13788720,1209257,4636368663043,768653974440,16722301235667720,-2240807306414,-371498810213,-12890,104177878709158654923,29167,-235729727564781263626,356315,38,6⟩
private def box57649a0 := curve57649a0.asBox
private theorem pass57649a0 : window curve57649a0 box57649a0 qs29 0 7=true := by decide +kernel
private theorem no57649a0 {u v:ℤ} : ¬ Parameters curve57649a0 u v := by
  apply misses (b:=box57649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57649a0
private def shape57649o0 : Shape 57649:=primeShape curve57649a0 (by
  constructor
  · change Nat.Prime 57649;norm_num
  · decide +kernel) no57649a0
theorem viaConic57649 : PowerfulEuclid.Cube.Primitive.SquareGoal 57649:=squareGoal (by decide +kernel) (clearNorm 57649 57649 (by norm_num) (by decide) (by decide) [shape57649o0] (by decide +kernel))
private def curve57697a0 : Chart := ⟨57697,13238927,4098888,1146128190514627,15840872466133,4151942488417794408,-289756624880936,-4004785659181,514424,-539973853176967000948099,100645,-105643726678762740094594,356093,16,15⟩
private def box57697a0 := curve57697a0.asBox
private theorem pass57697a0 : window curve57697a0 box57697a0 qs29 0 16=true := by decide +kernel
private theorem no57697a0 {u v:ℤ} : ¬ Parameters curve57697a0 u v := by
  apply misses (b:=box57697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57697a0
private def shape57697o0 : Shape 57697:=primeShape curve57697a0 (by
  constructor
  · change Nat.Prime 57697;norm_num
  · decide +kernel) no57697a0
theorem viaConic57697 : PowerfulEuclid.Cube.Primitive.SquareGoal 57697:=squareGoal (by decide +kernel) (clearNorm 57697 57697 (by norm_num) (by decide) (by decide) [shape57697o0] (by decide +kernel))
private def curve57713a0 : Chart := ⟨57713,13793119,1407044,171970683021498546823,113886844297300125,638640154401765588082424,8608178947322099258,5700729439647637,-160132682,-5119093584822833158399726390323,-9378279,-299803183622308248917755762138,356018,19,10⟩
private def box57713a0 := curve57713a0.asBox
private theorem pass57713a0 : window curve57713a0 box57713a0 qs29 0 11=true := by decide +kernel
private theorem no57713a0 {u v:ℤ} : ¬ Parameters curve57713a0 u v := by
  apply misses (b:=box57713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57713a0
private def shape57713o0 : Shape 57713:=primeShape curve57713a0 (by
  constructor
  · change Nat.Prime 57713;norm_num
  · decide +kernel) no57713a0
theorem viaConic57713 : PowerfulEuclid.Cube.Primitive.SquareGoal 57713:=squareGoal (by decide +kernel) (clearNorm 57713 57713 (by norm_num) (by decide) (by decide) [shape57713o0] (by decide +kernel))
private def curve57793a0 : Chart := ⟨57793,9724744,9922689,25185422787734924,336978829125,78538464344306803312,5269150316510539,70500786074,195829,3217738552217063901841617,-3810881,-62617991776557694209305482,355649,28,11⟩
private def box57793a0 := curve57793a0.asBox
private theorem pass57793a0 : window curve57793a0 box57793a0 qs29 0 12=true := by decide +kernel
private theorem no57793a0 {u v:ℤ} : ¬ Parameters curve57793a0 u v := by
  apply misses (b:=box57793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57793a0
private def shape57793o0 : Shape 57793:=primeShape curve57793a0 (by
  constructor
  · change Nat.Prime 57793;norm_num
  · decide +kernel) no57793a0
theorem viaConic57793 : PowerfulEuclid.Cube.Primitive.SquareGoal 57793:=squareGoal (by decide +kernel) (clearNorm 57793 57793 (by norm_num) (by decide) (by decide) [shape57793o0] (by decide +kernel))
private def curve57809a0 : Chart := ⟨57809,13171727,4438060,6269555368216089499,33869159736631,22753976856862813536320,1853498639663898866,10012901683053,20171597,135691650325337666200211467034,-21503084,-144648386295064449516174053715,355575,31,7⟩
private def box57809a0 := curve57809a0.asBox
private theorem pass57809a0 : window curve57809a0 box57809a0 qs29 0 8=true := by decide +kernel
private theorem no57809a0 {u v:ℤ} : ¬ Parameters curve57809a0 u v := by
  apply misses (b:=box57809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57809a0
private def shape57809o0 : Shape 57809:=primeShape curve57809a0 (by
  constructor
  · change Nat.Prime 57809;norm_num
  · decide +kernel) no57809a0
theorem viaConic57809 : PowerfulEuclid.Cube.Primitive.SquareGoal 57809:=squareGoal (by decide +kernel) (clearNorm 57809 57809 (by norm_num) (by decide) (by decide) [shape57809o0] (by decide +kernel))
private def curve58049a0 : Chart := ⟨58049,9546568,10221055,745806003972131,2363876005034,2296510913848925930,97970654968223,310523754493,-213039,-64268440954206609251366,285031,85986593973959998129573,354472,21,16⟩
private def box58049a0 := curve58049a0.asBox
private theorem pass58049a0 : window curve58049a0 box58049a0 qs29 0 17=true := by decide +kernel
private theorem no58049a0 {u v:ℤ} : ¬ Parameters curve58049a0 u v := by
  apply misses (b:=box58049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58049a0
private def shape58049o0 : Shape 58049:=primeShape curve58049a0 (by
  constructor
  · change Nat.Prime 58049;norm_num
  · decide +kernel) no58049a0
theorem viaConic58049 : PowerfulEuclid.Cube.Primitive.SquareGoal 58049:=squareGoal (by decide +kernel) (clearNorm 58049 58049 (by norm_num) (by decide) (by decide) [shape58049o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,0,5,3,0,0,3,5,11,3,0,0,3,7,47,3,13,5,3,11,7,3,5,31,3,131,0,3,241,13,3]
private def accepted : List ℕ:=[57649,57697,57713,57793,57809,58049]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3601+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3601 {b : ℕ} (lo : 57617≤b) (hi : b<58129) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3601,by omega⟩
  have eq : 16*(3601+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic57649
  · exact viaConic57697
  · exact viaConic57713
  · exact viaConic57793
  · exact viaConic57809
  · exact viaConic58049
#print axioms conicRange3601
end PrimeQuartic191889.AllSmall
