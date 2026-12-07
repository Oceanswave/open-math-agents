import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve69457a0 : Chart := ⟨69457,17692217,4697352,2075726241,21296,8730920251019,-191723963,-1967,-442,356441787148821,303,-244348102954961,309842,20,8⟩
private def box69457a0 := curve69457a0.asBox
private theorem pass69457a0 : window curve69457a0 box69457a0 qs29 0 9=true := by decide +kernel
private theorem no69457a0 {u v:ℤ} : ¬ Parameters curve69457a0 u v := by
  apply misses (b:=box69457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69457a0
private def shape69457o0 : Shape 69457:=primeShape curve69457a0 (by
  constructor
  · change Nat.Prime 69457;norm_num
  · decide +kernel) no69457a0
theorem viaConic69457 : PowerfulEuclid.Cube.Primitive.SquareGoal 69457:=squareGoal (by decide +kernel) (clearNorm 69457 69457 (by norm_num) (by decide) (by decide) [shape69457o0] (by decide +kernel))
private def curve69473a0 : Chart := ⟨69473,16059796,8797399,17349990965710,1178521770447,66725425326308624,5085019199697,345406855936,14417,281941881288989458729,101638,1987654084098655102053,309789,26,8⟩
private def box69473a0 := curve69473a0.asBox
private theorem pass69473a0 : window curve69473a0 box69473a0 qs29 0 9=true := by decide +kernel
private theorem no69473a0 {u v:ℤ} : ¬ Parameters curve69473a0 u v := by
  apply misses (b:=box69473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69473a0
private def shape69473o0 : Shape 69473:=primeShape curve69473a0 (by
  constructor
  · change Nat.Prime 69473;norm_num
  · decide +kernel) no69473a0
theorem viaConic69473 : PowerfulEuclid.Cube.Primitive.SquareGoal 69473:=squareGoal (by decide +kernel) (clearNorm 69473 69473 (by norm_num) (by decide) (by decide) [shape69473o0] (by decide +kernel))
private def shape69569o0 : Shape 69569:=badShape 69569 73 4142140 17875847 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape69569o1 : Shape 69569:=badShape 69569 73 12658228 13284295 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic69569 : PowerfulEuclid.Cube.Primitive.SquareGoal 69569:=squareGoal (by decide +kernel) (clearNorm 69569 73 (by norm_num) (by decide) (by decide) [shape69569o0,shape69569o1] (by decide +kernel))
private def curve69697a0 : Chart := ⟨69697,18398952,209087,755298317636039295671171,698707888060085101479996,1137204366648513447935389596,-122601470438886281586610,-113415603455235036797629,2340943156,-432122170001969309043836617376834803,11641868533,-2149009676063062441567971944993496500,309042,43,18⟩
private def box69697a0 := curve69697a0.asBox
private theorem pass69697a0 : window curve69697a0 box69697a0 qs29 0 19=true := by decide +kernel
private theorem no69697a0 {u v:ℤ} : ¬ Parameters curve69697a0 u v := by
  apply misses (b:=box69697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69697a0
private def shape69697o0 : Shape 69697:=primeShape curve69697a0 (by
  constructor
  · change Nat.Prime 69697;norm_num
  · decide +kernel) no69697a0
theorem viaConic69697 : PowerfulEuclid.Cube.Primitive.SquareGoal 69697:=squareGoal (by decide +kernel) (clearNorm 69697 69697 (by norm_num) (by decide) (by decide) [shape69697o0] (by decide +kernel))
private def curve69761a0 : Chart := ⟨69761,13532416,12504895,435551697538687,1858169872000,1595895644752689152,134052599308485,571901114623,-118397,-58154150551388686617680,-389749,-191436624435189989784827,308829,27,8⟩
private def box69761a0 := curve69761a0.asBox
private theorem pass69761a0 : window curve69761a0 box69761a0 qs29 0 9=true := by decide +kernel
private theorem no69761a0 {u v:ℤ} : ¬ Parameters curve69761a0 u v := by
  apply misses (b:=box69761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69761a0
private def shape69761o0 : Shape 69761:=primeShape curve69761a0 (by
  constructor
  · change Nat.Prime 69761;norm_num
  · decide +kernel) no69761a0
theorem viaConic69761 : PowerfulEuclid.Cube.Primitive.SquareGoal 69761:=squareGoal (by decide +kernel) (clearNorm 69761 69761 (by norm_num) (by decide) (by decide) [shape69761o0] (by decide +kernel))
private def curve69809a0 : Chart := ⟨69809,9427777,15852980,1905358550481883123,965285614928,5850338485749465950995,808442696996831043,409570212235,3762046,9338510780669754744864508783,-41195385,-102259128925149002582709039749,308670,57,4⟩
private def box69809a0 := curve69809a0.asBox
private theorem pass69809a0 : window curve69809a0 box69809a0 qs29 0 5=true := by decide +kernel
private theorem no69809a0 {u v:ℤ} : ¬ Parameters curve69809a0 u v := by
  apply misses (b:=box69809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69809a0
private def shape69809o0 : Shape 69809:=primeShape curve69809a0 (by
  constructor
  · change Nat.Prime 69809;norm_num
  · decide +kernel) no69809a0
theorem viaConic69809 : PowerfulEuclid.Cube.Primitive.SquareGoal 69809:=squareGoal (by decide +kernel) (clearNorm 69809 69809 (by norm_num) (by decide) (by decide) [shape69809o0] (by decide +kernel))
private def curve69857a0 : Chart := ⟨69857,18198313,3118268,32413069,116144,138186657623,-5937354,-21275,19,-480941776396,-97,2455334332127,308511,14,11⟩
private def box69857a0 := curve69857a0.asBox
private theorem pass69857a0 : window curve69857a0 box69857a0 qs29 0 12=true := by decide +kernel
private theorem no69857a0 {u v:ℤ} : ¬ Parameters curve69857a0 u v := by
  apply misses (b:=box69857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69857a0
private def shape69857o0 : Shape 69857:=primeShape curve69857a0 (by
  constructor
  · change Nat.Prime 69857;norm_num
  · decide +kernel) no69857a0
theorem viaConic69857 : PowerfulEuclid.Cube.Primitive.SquareGoal 69857:=squareGoal (by decide +kernel) (clearNorm 69857 69857 (by norm_num) (by decide) (by decide) [shape69857o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,31,5,3,0,0,3,5,19,3,11,0,3,7,43,3,17,5,3,0,7,3,5,0,3,71,0,3,211,0,3,47]
private def accepted : List ℕ:=[69457,69473,69569,69697,69761,69809,69857]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4337+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4337 {b : ℕ} (lo : 69393≤b) (hi : b<69905) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4337,by omega⟩
  have eq : 16*(4337+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic69457
  · exact viaConic69473
  · exact viaConic69569
  · exact viaConic69697
  · exact viaConic69761
  · exact viaConic69809
  · exact viaConic69857
#print axioms conicRange4337
end PrimeQuartic191889.AllSmall
