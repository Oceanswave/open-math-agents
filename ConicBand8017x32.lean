import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve128273a0 : Chart := ⟨128273,24176176,39065479,369727168639,4383867798,1782620885512154,43092295679,510946837,4773,991673461254943325,-2449,-508822188689159062,195581,11,10⟩
private def box128273a0 := curve128273a0.asBox
private theorem pass128273a0 : window curve128273a0 box128273a0 qs29 0 11=true := by decide +kernel
private theorem no128273a0 {u v:ℤ} : ¬ Parameters curve128273a0 u v := by
  apply misses (b:=box128273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128273a0
private def shape128273o0 : Shape 128273:=primeShape curve128273a0 (by
  constructor
  · change Nat.Prime 128273;norm_num
  · decide +kernel) no128273a0
theorem viaConic128273 : PowerfulEuclid.Cube.Primitive.SquareGoal 128273:=squareGoal (by decide +kernel) (clearNorm 128273 128273 (by norm_num) (by decide) (by decide) [shape128273o0] (by decide +kernel))
private def curve128321a0 : Chart := ⟨128321,7883840,45285919,6846368077331811,39542548917248,18574313300428737496,3366681077971450,19444930466891,-262819,-2400552780447865232848264,604195,5518634448737336091990141,195526,17,9⟩
private def box128321a0 := curve128321a0.asBox
private theorem pass128321a0 : window curve128321a0 box128321a0 qs29 0 10=true := by decide +kernel
private theorem no128321a0 {u v:ℤ} : ¬ Parameters curve128321a0 u v := by
  apply misses (b:=box128321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128321a0
private def shape128321o0 : Shape 128321:=primeShape curve128321a0 (by
  constructor
  · change Nat.Prime 128321;norm_num
  · decide +kernel) no128321a0
theorem viaConic128321 : PowerfulEuclid.Cube.Primitive.SquareGoal 128321:=squareGoal (by decide +kernel) (clearNorm 128321 128321 (by norm_num) (by decide) (by decide) [shape128321o0] (by decide +kernel))
private def shape128369o0 : Shape 128369:=badShape 128369 137 3967135 45821428 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape128369o1 : Shape 128369:=badShape 128369 137 26279620 37745503 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic128369 : PowerfulEuclid.Cube.Primitive.SquareGoal 128369:=squareGoal (by decide +kernel) (clearNorm 128369 137 (by norm_num) (by decide) (by decide) [shape128369o0,shape128369o1] (by decide +kernel))
private def curve128417a0 : Chart := ⟨128417,45800183,4478668,851193126302875970288922796749843940801993,455226698025286743905172546607086457593637,4496834461418827291538065991515365103298327908,121747008422065009137027449183423598498740,65111532184427804444724195472544105159517,-9391899086651019731,-6040745077653097911494134796803482259295905577461526077287903317,215192973052796137,138409269597225189081984809760334830301528142259178043731467188,195416,11,10⟩
private def box128417a0 := curve128417a0.asBox
private theorem pass128417a0 : window curve128417a0 box128417a0 qs29 0 11=true := by decide +kernel
private theorem no128417a0 {u v:ℤ} : ¬ Parameters curve128417a0 u v := by
  apply misses (b:=box128417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128417a0
private def curve128417a1 : Chart := ⟨128417,45800183,4478668,299988240340917060684293366729203537700935490530447762305432338659416,160436746816749267459424297223968095176806382658170905705881868084357,1584831239233271475570643856648147473331013555150578466150552924606829007,95460012247912946680649273574554987681375227578946537385314504233155,51052980605964291948603919554542544107966326738535818020231491565246,48203484390008023913492232859726,24309650259725838020274407667422599971669118326608470834853510895421836473298755095096893762294747906257,-217233640817484901656446299203231,-109553778108509931247127721336203766016442798284024584390956437691432780788063507939030247813149455492568,195416,13,8⟩
private def box128417a1 := curve128417a1.asBox
private theorem pass128417a1 : window curve128417a1 box128417a1 qs29 0 9=true := by decide +kernel
private theorem no128417a1 {u v:ℤ} : ¬ Parameters curve128417a1 u v := by
  apply misses (b:=box128417a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128417a1
private def shape128417o0 : Shape 128417:=doubleShape curve128417a0 curve128417a1 281 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no128417a0 no128417a1
private def shape128417o1 : Shape 128417:=badShape 128417 281 15519607 43322708 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic128417 : PowerfulEuclid.Cube.Primitive.SquareGoal 128417:=squareGoal (by decide +kernel) (clearNorm 128417 281 (by norm_num) (by decide) (by decide) [shape128417o0,shape128417o1] (by decide +kernel))
private def curve128449a0 : Chart := ⟨128449,42180345,18442268,24180807536830583,379872718888960,155943696214375715165,11568238904229942,181733317161287,879040,65580226169665012998908671,1914369,142820294858249273377443340,195380,9,9⟩
private def box128449a0 := curve128449a0.asBox
private theorem pass128449a0 : window curve128449a0 box128449a0 qs29 0 10=true := by decide +kernel
private theorem no128449a0 {u v:ℤ} : ¬ Parameters curve128449a0 u v := by
  apply misses (b:=box128449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128449a0
private def shape128449o0 : Shape 128449:=primeShape curve128449a0 (by
  constructor
  · change Nat.Prime 128449;norm_num
  · decide +kernel) no128449a0
theorem viaConic128449 : PowerfulEuclid.Cube.Primitive.SquareGoal 128449:=squareGoal (by decide +kernel) (clearNorm 128449 128449 (by norm_num) (by decide) (by decide) [shape128449o0] (by decide +kernel))
private def curve128657a0 : Chart := ⟨128657,45655468,6722287,1390216931053064,151942002438951,9183927113747631518,-498291783174079,-54460170670627,-318431,1048201849003005151680013,20331,-66924990946484788663184,195143,11,6⟩
private def box128657a0 := curve128657a0.asBox
private theorem pass128657a0 : window curve128657a0 box128657a0 qs29 0 7=true := by decide +kernel
private theorem no128657a0 {u v:ℤ} : ¬ Parameters curve128657a0 u v := by
  apply misses (b:=box128657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128657a0
private def shape128657o0 : Shape 128657:=primeShape curve128657a0 (by
  constructor
  · change Nat.Prime 128657;norm_num
  · decide +kernel) no128657a0
theorem viaConic128657 : PowerfulEuclid.Cube.Primitive.SquareGoal 128657:=squareGoal (by decide +kernel) (clearNorm 128657 128657 (by norm_num) (by decide) (by decide) [shape128657o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,0,3,37,0,3,7,0,3,0,5,3,19,7,3,5,59,3,23,13,3,197,0,3,11,5,3,7,199,3]
private def accepted : List ℕ:=[128273,128321,128369,128417,128449,128657]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8017+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8017 {b : ℕ} (lo : 128273≤b) (hi : b<128785) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8017,by omega⟩
  have eq : 16*(8017+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic128273
  · exact viaConic128321
  · exact viaConic128369
  · exact viaConic128417
  · exact viaConic128449
  · exact viaConic128657
#print axioms conicRange8017
end PrimeQuartic191889.AllSmall
