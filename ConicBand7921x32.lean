import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve126769a0 : Chart := ⟨126769,27254953,35977680,41781862024374282149004845395508653,9155314302430046409692524687659592,133305361962162358513166866871510233815,20561468632510076341116507822931272,4505464781353420775149741185069925,1032965349168099,67764105945140994854898569358966451761164151291045374,1329565242026632,87221512313292389268280120097789508810099705401480731,197318,15,10⟩
private def box126769a0 := curve126769a0.asBox
private theorem pass126769a0 : window curve126769a0 box126769a0 qs29 0 11=true := by decide +kernel
private theorem no126769a0 {u v:ℤ} : ¬ Parameters curve126769a0 u v := by
  apply misses (b:=box126769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126769a0
private def curve126769a1 : Chart := ⟨126769,27254953,35977680,155230161254430143355244194188162289949604454157,34013499752400673993359025957802318690280090912,495273621324785526313869510310687827109449427325015,-16572122914173297166043276133488421285514710060,-3631226651334166055875948702450940025317236667,3442769412360555925319,-182035114221321198775684780442713167961097585452426454834208884344471663,1106744952663166106711,-58518715528430777132915570929815935042686747903419738102305579653015926,197318,13,13⟩
private def box126769a1 := curve126769a1.asBox
private theorem pass126769a1 : window curve126769a1 box126769a1 qs29 0 14=true := by decide +kernel
private theorem no126769a1 {u v:ℤ} : ¬ Parameters curve126769a1 u v := by
  apply misses (b:=box126769a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126769a1
private def shape126769o0 : Shape 126769:=doubleShape curve126769a0 curve126769a1 17 7457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no126769a0 no126769a1
private def shape126769o1 : Shape 126769:=badShape 126769 17 30741128 33048585 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic126769 : PowerfulEuclid.Cube.Primitive.SquareGoal 126769:=squareGoal (by decide +kernel) (clearNorm 126769 17 (by norm_num) (by decide) (by decide) [shape126769o0,shape126769o1] (by decide +kernel))
private def curve126913a0 : Chart := ⟨126913,17833104,41547041,631625615,4836096,2619216823284,37896654,290159,127,19957967221259,-263,-41330278576308,197150,17,7⟩
private def box126913a0 := curve126913a0.asBox
private theorem pass126913a0 : window curve126913a0 box126913a0 qs29 0 8=true := by decide +kernel
private theorem no126913a0 {u v:ℤ} : ¬ Parameters curve126913a0 u v := by
  apply misses (b:=box126913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126913a0
private def shape126913o0 : Shape 126913:=primeShape curve126913a0 (by
  constructor
  · change Nat.Prime 126913;norm_num
  · decide +kernel) no126913a0
theorem viaConic126913 : PowerfulEuclid.Cube.Primitive.SquareGoal 126913:=squareGoal (by decide +kernel) (clearNorm 126913 126913 (by norm_num) (by decide) (by decide) [shape126913o0] (by decide +kernel))
private def curve126961a0 : Chart := ⟨126961,44877716,5699745,592005406625,268255500058,3269331271811124,-198338625222,-89873211451,-4627,5068040230381538920,6460,-7075759647344876037,197095,12,8⟩
private def box126961a0 := curve126961a0.asBox
private theorem pass126961a0 : window curve126961a0 box126961a0 qs29 0 9=true := by decide +kernel
private theorem no126961a0 {u v:ℤ} : ¬ Parameters curve126961a0 u v := by
  apply misses (b:=box126961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126961a0
private def shape126961o0 : Shape 126961:=primeShape curve126961a0 (by
  constructor
  · change Nat.Prime 126961;norm_num
  · decide +kernel) no126961a0
theorem viaConic126961 : PowerfulEuclid.Cube.Primitive.SquareGoal 126961:=squareGoal (by decide +kernel) (clearNorm 126961 126961 (by norm_num) (by decide) (by decide) [shape126961o0] (by decide +kernel))
private def curve127217a0 : Chart := ⟨127217,44426153,9231352,18876411721670409,562589253233296,124978997849170201867,7887682894802027,235083112985577,-319403,-16680383450988250153773273,-4058,-211923482384668644702811,196797,43,1⟩
private def box127217a0 := curve127217a0.asBox
private theorem pass127217a0 : window curve127217a0 box127217a0 qs29 0 2=true := by decide +kernel
private theorem no127217a0 {u v:ℤ} : ¬ Parameters curve127217a0 u v := by
  apply misses (b:=box127217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127217a0
private def shape127217o0 : Shape 127217:=primeShape curve127217a0 (by
  constructor
  · change Nat.Prime 127217;norm_num
  · decide +kernel) no127217a0
theorem viaConic127217 : PowerfulEuclid.Cube.Primitive.SquareGoal 127217:=squareGoal (by decide +kernel) (clearNorm 127217 127217 (by norm_num) (by decide) (by decide) [shape127217o0] (by decide +kernel))
private def ws : Array ℕ:=#[13,3,0,5,3,29,7,3,5,181,3,0,11,3,0,19,3,107,5,3,7,83,3,5,23,3,13,7,3,131,0,3]
private def accepted : List ℕ:=[126769,126913,126961,127217]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7921+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7921 {b : ℕ} (lo : 126737≤b) (hi : b<127249) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7921,by omega⟩
  have eq : 16*(7921+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic126769
  · exact viaConic126913
  · exact viaConic126961
  · exact viaConic127217
#print axioms conicRange7921
end PrimeQuartic191889.AllSmall
