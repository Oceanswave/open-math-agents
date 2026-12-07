import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve107297a0 : Chart := ⟨107297,34309928,7622417,71483938427219477902803960432184898545232133,39190875427435879604567400397579240388413948,282694163070266338614815132345573336513202213532,31378912769040708971098682327820835739225789,17203403847591920100265115172014014532453481,-14601645644001074977,-1811957746230047947430265694639111950398008732646515311172583011968,100653214075644632911,12490329882936457941440753456755517604225974707250707259427292593311,223608,15,11⟩
private def box107297a0 := curve107297a0.asBox
private theorem pass107297a0 : window curve107297a0 box107297a0 qs29 0 12=true := by decide +kernel
private theorem no107297a0 {u v:ℤ} : ¬ Parameters curve107297a0 u v := by
  apply misses (b:=box107297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107297a0
private def curve107297a1 : Chart := ⟨107297,34309928,7622417,5225534691098509317893251872655140763461997935139841302194469,2864885226335921984907801507984586241557310486235043161939812,20665175822673564679990333150568115506466712465698150591458933968,604699406571459730898237058046774739853416510798909133207980,331524810123591587562265909074234516998465208980282030000669,2831939519751415577193658146,6772232910499042880367752372464715928647632565261300998250005228886762937732076513195085497,33018342097113583046007596767,78959279123240823477528829830608092871372973713703726821093223623396585993602184100737262563,223608,19,9⟩
private def box107297a1 := curve107297a1.asBox
private theorem pass107297a1 : window curve107297a1 box107297a1 qs29 0 10=true := by decide +kernel
private theorem no107297a1 {u v:ℤ} : ¬ Parameters curve107297a1 u v := by
  apply misses (b:=box107297a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107297a1
private def shape107297o0 : Shape 107297:=doubleShape curve107297a0 curve107297a1 41 2617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no107297a0 no107297a1
private def shape107297o1 : Shape 107297:=badShape 107297 41 22324273 27145888 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic107297 : PowerfulEuclid.Cube.Primitive.SquareGoal 107297:=squareGoal (by decide +kernel) (clearNorm 107297 41 (by norm_num) (by decide) (by decide) [shape107297o0,shape107297o1] (by decide +kernel))
private def curve107377a0 : Chart := ⟨107377,31678452,15313823,2119745724616151,1863469099674,11925619129701539964,-493236566927759,-433604413315,67583,-187538267453199829593846,2290104,-6354884163882081922261295,223483,74,1⟩
private def box107377a0 := curve107377a0.asBox
private theorem pass107377a0 : window curve107377a0 box107377a0 qs29 0 2=true := by decide +kernel
private theorem no107377a0 {u v:ℤ} : ¬ Parameters curve107377a0 u v := by
  apply misses (b:=box107377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107377a0
private def shape107377o0 : Shape 107377:=primeShape curve107377a0 (by
  constructor
  · change Nat.Prime 107377;norm_num
  · decide +kernel) no107377a0
theorem viaConic107377 : PowerfulEuclid.Cube.Primitive.SquareGoal 107377:=squareGoal (by decide +kernel) (clearNorm 107377 107377 (by norm_num) (by decide) (by decide) [shape107377o0] (by decide +kernel))
private def curve107441a0 : Chart := ⟨107441,27928640,21453289,2421914679439,89989120,12798861441603080,919644338044,34170479,1531,7440593698225431009,-46401,-225506850549548154310,223383,26,4⟩
private def box107441a0 := curve107441a0.asBox
private theorem pass107441a0 : window curve107441a0 box107441a0 qs29 0 5=true := by decide +kernel
private theorem no107441a0 {u v:ℤ} : ¬ Parameters curve107441a0 u v := by
  apply misses (b:=box107441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107441a0
private def shape107441o0 : Shape 107441:=primeShape curve107441a0 (by
  constructor
  · change Nat.Prime 107441;norm_num
  · decide +kernel) no107441a0
theorem viaConic107441 : PowerfulEuclid.Cube.Primitive.SquareGoal 107441:=squareGoal (by decide +kernel) (clearNorm 107441 107441 (by norm_num) (by decide) (by decide) [shape107441o0] (by decide +kernel))
private def curve107473a0 : Chart := ⟨107473,34488729,7203376,5915102244997703,1754065770282000,30840178502825218269,2302249518190517,682709597779367,325721,3909784110582864471341557,1139365,13676340098287323747594024,223333,14,8⟩
private def box107473a0 := curve107473a0.asBox
private theorem pass107473a0 : window curve107473a0 box107473a0 qs29 0 9=true := by decide +kernel
private theorem no107473a0 {u v:ℤ} : ¬ Parameters curve107473a0 u v := by
  apply misses (b:=box107473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107473a0
private def shape107473o0 : Shape 107473:=primeShape curve107473a0 (by
  constructor
  · change Nat.Prime 107473;norm_num
  · decide +kernel) no107473a0
theorem viaConic107473 : PowerfulEuclid.Cube.Primitive.SquareGoal 107473:=squareGoal (by decide +kernel) (clearNorm 107473 107473 (by norm_num) (by decide) (by decide) [shape107473o0] (by decide +kernel))
private def curve107713a0 : Chart := ⟨107713,34196679,8960084,408653212399163294960,129575316194681841,2389520590334198653969989,6313809327352079679,2001975795519899,-67237159,-2482313773389447134205429171703,-488564159,-18037191920469629280410786489464,222960,26,3⟩
private def box107713a0 := curve107713a0.asBox
private theorem pass107713a0 : window curve107713a0 box107713a0 qs29 0 4=true := by decide +kernel
private theorem no107713a0 {u v:ℤ} : ¬ Parameters curve107713a0 u v := by
  apply misses (b:=box107713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107713a0
private def shape107713o0 : Shape 107713:=primeShape curve107713a0 (by
  constructor
  · change Nat.Prime 107713;norm_num
  · decide +kernel) no107713a0
theorem viaConic107713 : PowerfulEuclid.Cube.Primitive.SquareGoal 107713:=squareGoal (by decide +kernel) (clearNorm 107713 107713 (by norm_num) (by decide) (by decide) [shape107713o0] (by decide +kernel))
private def shape107729o0 : Shape 107729:=badShape 107729 17 19138408 29731705 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape107729o1 : Shape 107729:=badShape 107729 17 22036583 27652160 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic107729 : PowerfulEuclid.Cube.Primitive.SquareGoal 107729:=squareGoal (by decide +kernel) (clearNorm 107729 17 (by norm_num) (by decide) (by decide) [shape107729o0,shape107729o1] (by decide +kernel))
private def curve107761a0 : Chart := ⟨107761,34608816,7321015,295,16,1712852,129,7,0,1,1,749004,222885,44,2⟩
private def box107761a0 := curve107761a0.asBox
private theorem pass107761a0 : window curve107761a0 box107761a0 qs29 0 3=true := by decide +kernel
private theorem no107761a0 {u v:ℤ} : ¬ Parameters curve107761a0 u v := by
  apply misses (b:=box107761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107761a0
private def shape107761o0 : Shape 107761:=primeShape curve107761a0 (by
  constructor
  · change Nat.Prime 107761;norm_num
  · decide +kernel) no107761a0
theorem viaConic107761 : PowerfulEuclid.Cube.Primitive.SquareGoal 107761:=squareGoal (by decide +kernel) (clearNorm 107761 107761 (by norm_num) (by decide) (by decide) [shape107761o0] (by decide +kernel))
private def curve107777a0 : Chart := ⟨107777,25956583,24045388,258166763817120463,86036047459904493,685344466289918597024,91020169080579220,30333167101139947,-2070637,-500322677103335602931078813,-4393096,-1061492454492001844791776931,222860,17,13⟩
private def box107777a0 := curve107777a0.asBox
private theorem pass107777a0 : window curve107777a0 box107777a0 qs29 0 14=true := by decide +kernel
private theorem no107777a0 {u v:ℤ} : ¬ Parameters curve107777a0 u v := by
  apply misses (b:=box107777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107777a0
private def shape107777o0 : Shape 107777:=primeShape curve107777a0 (by
  constructor
  · change Nat.Prime 107777;norm_num
  · decide +kernel) no107777a0
theorem viaConic107777 : PowerfulEuclid.Cube.Primitive.SquareGoal 107777:=squareGoal (by decide +kernel) (clearNorm 107777 107777 (by norm_num) (by decide) (by decide) [shape107777o0] (by decide +kernel))
private def ws : Array ℕ:=#[71,0,3,29,5,3,0,11,3,5,0,3,0,47,3,19,53,3,7,5,3,23,37,3,5,7,3,0,0,3,0,0]
private def accepted : List ℕ:=[107297,107377,107441,107473,107713,107729,107761,107777]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6705+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6705 {b : ℕ} (lo : 107281≤b) (hi : b<107793) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6705,by omega⟩
  have eq : 16*(6705+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic107297
  · exact viaConic107377
  · exact viaConic107441
  · exact viaConic107473
  · exact viaConic107713
  · exact viaConic107729
  · exact viaConic107761
  · exact viaConic107777
#print axioms conicRange6705
end PrimeQuartic191889.AllSmall
