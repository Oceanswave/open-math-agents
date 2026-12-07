import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve145361a0 : Chart := ⟨145361,53776460,13399409,18027361547,5485322524,114928202609426,6575304010,2000717803,589,24690255151381437,-1538,-64471328391892445,178070,16,5⟩
private def box145361a0 := curve145361a0.asBox
private theorem pass145361a0 : window curve145361a0 box145361a0 qs29 0 6=true := by decide +kernel
private theorem no145361a0 {u v:ℤ} : ¬ Parameters curve145361a0 u v := by
  apply misses (b:=box145361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145361a0
private def shape145361o0 : Shape 145361:=primeShape curve145361a0 (by
  constructor
  · change Nat.Prime 145361;norm_num
  · decide +kernel) no145361a0
theorem viaConic145361 : PowerfulEuclid.Cube.Primitive.SquareGoal 145361:=squareGoal (by decide +kernel) (clearNorm 145361 145361 (by norm_num) (by decide) (by decide) [shape145361o0] (by decide +kernel))
private def curve145441a0 : Chart := ⟨145441,43139980,34863561,2496884468429993,155032146126,16398971969917934488,967743088641334,60087396845,-490653,-3118550008058631915513449,400619,2546301328389801059732810,177997,9,8⟩
private def box145441a0 := curve145441a0.asBox
private theorem pass145441a0 : window curve145441a0 box145441a0 qs29 0 9=true := by decide +kernel
private theorem no145441a0 {u v:ℤ} : ¬ Parameters curve145441a0 u v := by
  apply misses (b:=box145441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145441a0
private def shape145441o0 : Shape 145441:=primeShape curve145441a0 (by
  constructor
  · change Nat.Prime 145441;norm_num
  · decide +kernel) no145441a0
theorem viaConic145441 : PowerfulEuclid.Cube.Primitive.SquareGoal 145441:=squareGoal (by decide +kernel) (clearNorm 145441 145441 (by norm_num) (by decide) (by decide) [shape145441o0] (by decide +kernel))
private def shape145489o0 : Shape 145489:=badShape 145489 73 14259663 53630540 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve145489a0 : Chart := ⟨145489,52642575,17559388,4604851772231116642007156093966589175479628112,2261707036485032000567586073615989433393286475,21936919055010055685576315217006528568791062154285,-1056183147448860584942454345350282148619245427,-518752171526381066800431593793999660519370927,-138181422705643019195,695262604690251342934029564047052611398779575563279180715589803261797,-958963137282284941877,4825042292762474928679204770698273534601924343527815982950953189142046,177953,46,2⟩
private def box145489a0 := curve145489a0.asBox
private theorem pass145489a0 : window curve145489a0 box145489a0 qs29 0 3=true := by decide +kernel
private theorem no145489a0 {u v:ℤ} : ¬ Parameters curve145489a0 u v := by
  apply misses (b:=box145489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145489a0
private def curve145489a1 : Chart := ⟨145489,52642575,17559388,1050452773529692694308264735233261565831755312146501498677705486935656,515937655955468981867295657769000996203249571902119674313603934594675,5004221330856607954316257848244511311603255958661900046631953595223652155,-71053596274632254919563909257636855874989323432095633211707493043883,-34898499802098697961745174299068692440248971009642597134233414497154,-246795001140037621673399940480341,83537678184263268848215848380655985822259128583961467198874310691377136524216038983895547238462899144034,-39621037964435308362627185955353,13411331281063441298147569701784582243214282057605478054538940986048424822029740332552944370509255645261,177953,13,9⟩
private def box145489a1 := curve145489a1.asBox
private theorem pass145489a1 : window curve145489a1 box145489a1 qs29 0 10=true := by decide +kernel
private theorem no145489a1 {u v:ℤ} : ¬ Parameters curve145489a1 u v := by
  apply misses (b:=box145489a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145489a1
private def shape145489o1 : Shape 145489:=doubleShape curve145489a0 curve145489a1 73 1993 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no145489a0 no145489a1
theorem viaConic145489 : PowerfulEuclid.Cube.Primitive.SquareGoal 145489:=squareGoal (by decide +kernel) (clearNorm 145489 73 (by norm_num) (by decide) (by decide) [shape145489o0,shape145489o1] (by decide +kernel))
private def curve145601a0 : Chart := ⟨145601,27293695,48391576,286575463859,1767600765,1480674634326380,91502766548,564390119,3189,1507680704332035905,-590,-278937477439918841,177850,15,6⟩
private def box145601a0 := curve145601a0.asBox
private theorem pass145601a0 : window curve145601a0 box145601a0 qs29 0 7=true := by decide +kernel
private theorem no145601a0 {u v:ℤ} : ¬ Parameters curve145601a0 u v := by
  apply misses (b:=box145601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145601a0
private def shape145601o0 : Shape 145601:=primeShape curve145601a0 (by
  constructor
  · change Nat.Prime 145601;norm_num
  · decide +kernel) no145601a0
theorem viaConic145601 : PowerfulEuclid.Cube.Primitive.SquareGoal 145601:=squareGoal (by decide +kernel) (clearNorm 145601 145601 (by norm_num) (by decide) (by decide) [shape145601o0] (by decide +kernel))
private def curve145633a0 : Chart := ⟨145633,51411896,21107889,5868130725171,17765207822,42023199905119406,-2594620045049,-7854965487,-3861,71740253944654608407,30494,-566601218282387368237,177821,9,6⟩
private def box145633a0 := curve145633a0.asBox
private theorem pass145633a0 : window curve145633a0 box145633a0 qs29 0 7=true := by decide +kernel
private theorem no145633a0 {u v:ℤ} : ¬ Parameters curve145633a0 u v := by
  apply misses (b:=box145633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145633a0
private def shape145633o0 : Shape 145633:=primeShape curve145633a0 (by
  constructor
  · change Nat.Prime 145633;norm_num
  · decide +kernel) no145633a0
theorem viaConic145633 : PowerfulEuclid.Cube.Primitive.SquareGoal 145633:=squareGoal (by decide +kernel) (clearNorm 145633 145633 (by norm_num) (by decide) (by decide) [shape145633o0] (by decide +kernel))
private def ws : Array ℕ:=#[179,3,7,19,3,13,5,3,31,7,3,5,0,3,347,11,3,0,13,3,0,5,3,7,59,3,5,0,3,0,7,3]
private def accepted : List ℕ:=[145361,145441,145489,145601,145633]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9073+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9073 {b : ℕ} (lo : 145169≤b) (hi : b<145681) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9073,by omega⟩
  have eq : 16*(9073+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic145361
  · exact viaConic145441
  · exact viaConic145489
  · exact viaConic145601
  · exact viaConic145633
#print axioms conicRange9073
end PrimeQuartic191889.AllSmall
