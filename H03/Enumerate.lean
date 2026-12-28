import Order
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

theorem enumerate (h : Trans P r L) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Way P L a b c d ∨
    Way P L a b d c ∨
    Way P L a c b d ∨
    Way P L b a c d ∨
    Way P L a d c b ∨
    Way P L b a d c ∨
    Way P L b d a c ∨
    Way P L c b a d ∨
    Way P L a c d b ∨
    Way P L a d b c ∨
    Way P L c a b d ∨
    Way P L b c a d := by
  rcases lt_or_gt_of_ne (h.2.ne (show b ≠ a from ab.symm)) with hba|hab
  · rcases lt_or_gt_of_ne (h.2.ne (show c ≠ b from bc.symm)) with hcb|hbc
    · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
      · exact Or.inl (Or.inr ⟨hdc,hcb,hba⟩)
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
        · exact Or.inr (Or.inl (Or.inr ⟨hcd,hdb,hba⟩))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hcb,hbd,hda⟩))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hcb,hba,had⟩))))))))
    · rcases lt_or_gt_of_ne (h.2.ne (show c ≠ a from ac.symm)) with hca|hac
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hdb,hbc,hca⟩)))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hbd,hdc,hca⟩)))))))))
          · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hbc,hcd,hda⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc,hca,had⟩)))))))))))
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hdb,hba,hac⟩)))))))))))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hbd,hda,hac⟩)))))))
          · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hba,had,hdc⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hba,hac,hcd⟩))))
  · rcases lt_or_gt_of_ne (h.2.ne (show c ≠ a from ac.symm)) with hca|hac
    · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hdc,hca,hab⟩))))
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hcd,hda,hab⟩))))))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hca,had,hdb⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hca,hab,hbd⟩)))))))))))
    · rcases lt_or_gt_of_ne (h.2.ne (show c ≠ b from bc.symm)) with hcb|hbc
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hda,hac,hcb⟩)))))))))))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨had,hdc,hcb⟩)))))
          · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hac,hcd,hdb⟩)))))))))
            · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hac,hcb,hbd⟩)))
      · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ a from ad.symm)) with hda|had
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hda,hab,hbc⟩))))))))
        · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ b from bd.symm)) with hdb|hbd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨had,hdb,hbc⟩))))))))))
          · rcases lt_or_gt_of_ne (h.2.ne (show d ≠ c from cd.symm)) with hdc|hcd
            · exact Or.inr (Or.inl (Or.inl ⟨hab,hbd,hdc⟩))
            · exact Or.inl (Or.inl ⟨hab,hbc,hcd⟩)

set_option linter.unusedSimpArgs false in
theorem neighbors [FiniteDimensional ℝ E] (h : Family P r) (t : Trans P r L) (s : Trans P r M)
    (w : Way P L a b c d) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Way P M a b c d ∨ Way P M a b d c ∨ Way P M a c b d ∨ Way P M b a c d := by
  rcases enumerate s ab ac ad bc bd cd with u|u|u|u|u|u|u|u|u|u|u|u
  · exact .inl u
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr u))
  · have f := far h t w
    have g := far h s u
    simp only [dist_comm (P d) (P a),dist_comm (P c) (P b),dist_comm (P b) (P a),
      dist_comm (P d) (P c)] at f g
    rcases f with ⟨f1,f2,f3⟩
    rcases g with ⟨g1,g2,g3⟩
    exfalso; linarith
  · have f := far h t w
    have g := far h s u
    simp only [dist_comm (P d) (P a),dist_comm (P c) (P b),dist_comm (P b) (P a),
      dist_comm (P d) (P c)] at f g
    rcases f with ⟨f1,f2,f3⟩
    rcases g with ⟨g1,g2,g3⟩
    exfalso; linarith
  · have f := far h t w
    have g := far h s u
    simp only [dist_comm (P d) (P a),dist_comm (P c) (P b),dist_comm (P b) (P a),
      dist_comm (P d) (P c)] at f g
    rcases f with ⟨f1,f2,f3⟩
    rcases g with ⟨g1,g2,g3⟩
    exfalso; linarith
  · have f := far h t w
    have g := far h s u
    simp only [dist_comm (P d) (P a),dist_comm (P c) (P b),dist_comm (P b) (P a),
      dist_comm (P d) (P c)] at f g
    rcases f with ⟨f1,f2,f3⟩
    rcases g with ⟨g1,g2,g3⟩
    exfalso; linarith
  · exact (bad h t s w u).elim
  · exact (bad h s t u w).elim
  · exact (bad h t s w.flip u.flip).elim
  · exact (bad h s t u.flip w.flip).elim
end FourBalls
