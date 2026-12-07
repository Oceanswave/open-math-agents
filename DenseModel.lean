import DenseMoves
open private PrimeFourthUniversal.Cross.Net.Dense.lookup_ok from DenseMoves
namespace PrimeFourthUniversal.Cross.Net.Dense
open Code

def assemble : List (List (Option Op))→List Bool→List (List Op)×List Bool
  | [],mask=>([],mask)
  | a::as,mask=>let z:=assemble as (flags a); (codes mask a::z.1,z.2)

theorem full (ops : List (List (Option Op))) (mask : List Bool) (xs : List ℕ) :
    unpack (assemble ops mask).2 ((assemble ops mask).1.foldl Dense.step xs)=
      ops.foldl Code.step (unpack mask xs) := by
  induction ops generalizing mask xs with
  | nil=>rfl
  | cons o os ih=>simp only [assemble,List.foldl_cons,ih,advance]

def compute (ss : List (List Op)) (index : ℕ) := val ((0::ss.foldl Dense.step [1])) index

theorem sound (ops : List (List (Option Op))) (target : ℕ) :
    Code.run ops target=compute (assemble ops [true]).1 (lookup (assemble ops [true]).2 target) := by
  have h:=full ops [true] [1]
  change _=ops.foldl Code.step [1] at h
  rw [Code.run,←h]
  simpa [compute,val] using (PrimeFourthUniversal.Cross.Net.Dense.lookup_ok ((assemble ops [true]).1.foldl Dense.step [1]) (assemble ops [true]).2 target).symm
end PrimeFourthUniversal.Cross.Net.Dense

