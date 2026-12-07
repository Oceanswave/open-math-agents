import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve63281a0 : Chart := ⟨63281,15602020,3159871,18932892543232481746379,3999378106288166666240,69746173748598880050631250,3160861255216126914829,667699310723895615459,-668903241,-7788828667012338283400281903361006,2120716274,24693998619048091525692281536793123,332256,16,14⟩
private def box63281a0 := curve63281a0.asBox
private theorem pass63281a0 : window curve63281a0 box63281a0 qs29 0 15=true := by decide +kernel
private theorem no63281a0 {u v:ℤ} : ¬ Parameters curve63281a0 u v := by
  apply misses (b:=box63281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63281a0
private def shape63281o0 : Shape 63281:=primeShape curve63281a0 (by
  constructor
  · change Nat.Prime 63281;norm_num
  · decide +kernel) no63281a0
theorem viaConic63281 : PowerfulEuclid.Cube.Primitive.SquareGoal 63281:=squareGoal (by decide +kernel) (clearNorm 63281 63281 (by norm_num) (by decide) (by decide) [shape63281o0] (by decide +kernel))
private def curve63313a0 : Chart := ⟨63313,13361959,8674704,46847707668571,463099478283,170136212714162032,11866775259071,117305578114,55471,2390601175159785429715,87642,3777055906570170262499,332130,15,15⟩
private def box63313a0 := curve63313a0.asBox
private theorem pass63313a0 : window curve63313a0 box63313a0 qs29 0 16=true := by decide +kernel
private theorem no63313a0 {u v:ℤ} : ¬ Parameters curve63313a0 u v := by
  apply misses (b:=box63313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63313a0
private def shape63313o0 : Shape 63313:=primeShape curve63313a0 (by
  constructor
  · change Nat.Prime 63313;norm_num
  · decide +kernel) no63313a0
theorem viaConic63313 : PowerfulEuclid.Cube.Primitive.SquareGoal 63313:=squareGoal (by decide +kernel) (clearNorm 63313 63313 (by norm_num) (by decide) (by decide) [shape63313o0] (by decide +kernel))
private def curve63361a0 : Chart := ⟨63361,15008300,5396391,2079,100,7904150,395,19,0,1,1,1501750,331941,21,10⟩
private def box63361a0 := curve63361a0.asBox
private theorem pass63361a0 : window curve63361a0 box63361a0 qs29 0 11=true := by decide +kernel
private theorem no63361a0 {u v:ℤ} : ¬ Parameters curve63361a0 u v := by
  apply misses (b:=box63361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63361a0
private def shape63361o0 : Shape 63361:=primeShape curve63361a0 (by
  constructor
  · change Nat.Prime 63361;norm_num
  · decide +kernel) no63361a0
theorem viaConic63361 : PowerfulEuclid.Cube.Primitive.SquareGoal 63361:=squareGoal (by decide +kernel) (clearNorm 63361 63361 (by norm_num) (by decide) (by decide) [shape63361o0] (by decide +kernel))
private def curve63377a0 : Chart := ⟨63377,13537708,8443537,214332578606557925655301,668321702418555399574,787068215533886439755953168,78838918367158013615254,245831783868457657697,-1318657933,-381765777681068082184476948317891829,8663853788,2508279665497517285037920386501513847,331878,22,11⟩
private def box63377a0 := curve63377a0.asBox
private theorem pass63377a0 : window curve63377a0 box63377a0 qs29 0 12=true := by decide +kernel
private theorem no63377a0 {u v:ℤ} : ¬ Parameters curve63377a0 u v := by
  apply misses (b:=box63377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63377a0
private def shape63377o0 : Shape 63377:=primeShape curve63377a0 (by
  constructor
  · change Nat.Prime 63377;norm_num
  · decide +kernel) no63377a0
theorem viaConic63377 : PowerfulEuclid.Cube.Primitive.SquareGoal 63377:=squareGoal (by decide +kernel) (clearNorm 63377 63377 (by norm_num) (by decide) (by decide) [shape63377o0] (by decide +kernel))
private def curve63409a0 : Chart := ⟨63409,14778423,6045400,20652163198871476,6049333451835999,65206125050848306155,-10003536684335863,-2930188402952786,-1445983,45670903201982546899890216,2059685,-65054481457648825824024473,331753,19,16⟩
private def box63409a0 := curve63409a0.asBox
private theorem pass63409a0 : window curve63409a0 box63409a0 qs29 0 17=true := by decide +kernel
private theorem no63409a0 {u v:ℤ} : ¬ Parameters curve63409a0 u v := by
  apply misses (b:=box63409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63409a0
private def shape63409o0 : Shape 63409:=primeShape curve63409a0 (by
  constructor
  · change Nat.Prime 63409;norm_num
  · decide +kernel) no63409a0
theorem viaConic63409 : PowerfulEuclid.Cube.Primitive.SquareGoal 63409:=squareGoal (by decide +kernel) (clearNorm 63409 63409 (by norm_num) (by decide) (by decide) [shape63409o0] (by decide +kernel))
private def curve63473a0 : Chart := ⟨63473,15985024,447671,216611879421113307761,11609438037704273250,863494421363659616732102,-90166827302211431339,-4832542875390307909,-155032165,55724459662880275591853879901176,140403349,-50466306510547676858794056425445,331502,20,9⟩
private def box63473a0 := curve63473a0.asBox
private theorem pass63473a0 : window curve63473a0 box63473a0 qs29 0 10=true := by decide +kernel
private theorem no63473a0 {u v:ℤ} : ¬ Parameters curve63473a0 u v := by
  apply misses (b:=box63473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63473a0
private def shape63473o0 : Shape 63473:=primeShape curve63473a0 (by
  constructor
  · change Nat.Prime 63473;norm_num
  · decide +kernel) no63473a0
theorem viaConic63473 : PowerfulEuclid.Cube.Primitive.SquareGoal 63473:=squareGoal (by decide +kernel) (clearNorm 63473 63473 (by norm_num) (by decide) (by decide) [shape63473o0] (by decide +kernel))
private def curve63521a0 : Chart := ⟨63521,9063119,13197040,1541384529444,55429338641,4387465971447905,-465998832857,-16757665994,7341,-9737395690705237432,18100,-24008563138777386939,331314,27,11⟩
private def box63521a0 := curve63521a0.asBox
private theorem pass63521a0 : window curve63521a0 box63521a0 qs29 0 12=true := by decide +kernel
private theorem no63521a0 {u v:ℤ} : ¬ Parameters curve63521a0 u v := by
  apply misses (b:=box63521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63521a0
private def shape63521o0 : Shape 63521:=primeShape curve63521a0 (by
  constructor
  · change Nat.Prime 63521;norm_num
  · decide +kernel) no63521a0
theorem viaConic63521 : PowerfulEuclid.Cube.Primitive.SquareGoal 63521:=squareGoal (by decide +kernel) (clearNorm 63521 63521 (by norm_num) (by decide) (by decide) [shape63521o0] (by decide +kernel))
private def curve63601a0 : Chart := ⟨63601,14243049,7376120,10028426349733,303726423168,37231253406257025,-1132885386142,-34311188435,-8627,36284458023303708683,-123141,517920997501755186152,331001,46,5⟩
private def box63601a0 := curve63601a0.asBox
private theorem pass63601a0 : window curve63601a0 box63601a0 qs29 0 6=true := by decide +kernel
private theorem no63601a0 {u v:ℤ} : ¬ Parameters curve63601a0 u v := by
  apply misses (b:=box63601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63601a0
private def shape63601o0 : Shape 63601:=primeShape curve63601a0 (by
  constructor
  · change Nat.Prime 63601;norm_num
  · decide +kernel) no63601a0
theorem viaConic63601 : PowerfulEuclid.Cube.Primitive.SquareGoal 63601:=squareGoal (by decide +kernel) (clearNorm 63601 63601 (by norm_num) (by decide) (by decide) [shape63601o0] (by decide +kernel))
private def curve63617a0 : Chart := ⟨63617,14165863,7536188,16150630459744604682628,1261321859226080219303,58012807314033157726792229,5086672671161763115853,397255788054586203695,725425435,13254427446966564888498039492974489,-508708321,-9294735484926411172177041024571662,330939,41,6⟩
private def box63617a0 := curve63617a0.asBox
private theorem pass63617a0 : window curve63617a0 box63617a0 qs29 0 7=true := by decide +kernel
private theorem no63617a0 {u v:ℤ} : ¬ Parameters curve63617a0 u v := by
  apply misses (b:=box63617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63617a0
private def shape63617o0 : Shape 63617:=primeShape curve63617a0 (by
  constructor
  · change Nat.Prime 63617;norm_num
  · decide +kernel) no63617a0
theorem viaConic63617 : PowerfulEuclid.Cube.Primitive.SquareGoal 63617:=squareGoal (by decide +kernel) (clearNorm 63617 63617 (by norm_num) (by decide) (by decide) [shape63617o0] (by decide +kernel))
private def curve63649a0 : Chart := ⟨63649,16005132,1300105,558488,117,2234272170,23867,5,2,190963365,17,1623188602,330814,20,8⟩
private def box63649a0 := curve63649a0.asBox
private theorem pass63649a0 : window curve63649a0 box63649a0 qs29 0 9=true := by decide +kernel
private theorem no63649a0 {u v:ℤ} : ¬ Parameters curve63649a0 u v := by
  apply misses (b:=box63649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63649a0
private def shape63649o0 : Shape 63649:=primeShape curve63649a0 (by
  constructor
  · change Nat.Prime 63649;norm_num
  · decide +kernel) no63649a0
theorem viaConic63649 : PowerfulEuclid.Cube.Primitive.SquareGoal 63649:=squareGoal (by decide +kernel) (clearNorm 63649 63649 (by norm_num) (by decide) (by decide) [shape63649o0] (by decide +kernel))
private def curve63697a0 : Chart := ⟨63697,14304753,7335692,586085032148443,67732762526352,2065328566267917981,175902768489740,20328757419667,-37031,-22954436536337133674395,658188,407991538845255740835589,330627,30,8⟩
private def box63697a0 := curve63697a0.asBox
private theorem pass63697a0 : window curve63697a0 box63697a0 qs29 0 9=true := by decide +kernel
private theorem no63697a0 {u v:ℤ} : ¬ Parameters curve63697a0 u v := by
  apply misses (b:=box63697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63697a0
private def shape63697o0 : Shape 63697:=primeShape curve63697a0 (by
  constructor
  · change Nat.Prime 63697;norm_num
  · decide +kernel) no63697a0
theorem viaConic63697 : PowerfulEuclid.Cube.Primitive.SquareGoal 63697:=squareGoal (by decide +kernel) (clearNorm 63697 63697 (by norm_num) (by decide) (by decide) [shape63697o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,0,3,0,7,3,0,0,3,0,5,3,23,0,3,5,0,3,7,11,3,0,0,3,0,5,3,0,13,3,5]
private def accepted : List ℕ:=[63281,63313,63361,63377,63409,63473,63521,63601,63617,63649,63697]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3953+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3953 {b : ℕ} (lo : 63249≤b) (hi : b<63761) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3953,by omega⟩
  have eq : 16*(3953+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic63281
  · exact viaConic63313
  · exact viaConic63361
  · exact viaConic63377
  · exact viaConic63409
  · exact viaConic63473
  · exact viaConic63521
  · exact viaConic63601
  · exact viaConic63617
  · exact viaConic63649
  · exact viaConic63697
#print axioms conicRange3953
end PrimeQuartic191889.AllSmall
