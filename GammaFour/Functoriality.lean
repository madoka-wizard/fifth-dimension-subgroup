import GammaFour.Dimension

namespace GammaFour

noncomputable section
variable {G H : Type*} [Group G] [Group H]

def groupRingMap (f : G →* H) : Tahara.ZG G →ₐ[ℤ] Tahara.ZG H :=
  MonoidAlgebra.mapDomainAlgHom ℤ ℤ f

@[simp] theorem groupRingMap_delta (f : G →* H) (g : G) :
    groupRingMap f (Tahara.delta G g) = Tahara.delta H (f g) := by
  rw [Tahara.delta, map_sub, map_one]
  congr 1
  exact MonoidAlgebra.mapDomain_single

@[simp] theorem groupRingMap_deltaWord (f : G →* H) (w : List G) :
    groupRingMap f (Tahara.deltaWord G w) = Tahara.deltaWord H (w.map f) := by
  induction w with
  | nil => simp
  | cons g w ih => simp [ih]

theorem augmentationPower_map (f : G →* H) (n : ℕ) {x : Tahara.ZG G}
    (hx : x ∈ Tahara.AugPow G n) : groupRingMap f x ∈ Tahara.AugPow H n := by
  by_cases hn : n = 0
  · subst n; simp [Tahara.AugPow]
  rw [Tahara.AugPow_eq_positive G hn] at hx
  rw [Tahara.AugPow_eq_positive H hn]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [groupRingMap_deltaWord]
    apply Submodule.subset_span
    exact ⟨w.map f, by simpa using hw, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using (Submodule.add_mem _ hx hy)
  | smul z x _ hx => simpa using (Submodule.smul_mem _ z hx)

theorem map_mem_dimensionSubgroup (f : G →* H) (n : ℕ) {g : G}
    (hg : g ∈ dimensionSubgroup G n) : f g ∈ dimensionSubgroup H n := by
  rw [mem_dimensionSubgroup_iff] at hg ⊢
  simpa using augmentationPower_map f n hg

theorem dimensionSubgroup_map (f : G →* H) (n : ℕ) :
    (dimensionSubgroup G n).map f ≤ dimensionSubgroup H n := by
  rintro _ ⟨g, hg, rfl⟩
  exact map_mem_dimensionSubgroup f n hg

/-- Triviality in a quotient gives an inclusion in the quotient kernel. -/
theorem dimensionSubgroup_le_of_quotient_eq_bot (N : Subgroup G) [N.Normal]
    (n : ℕ) (h : dimensionSubgroup (G ⧸ N) n = ⊥) : dimensionSubgroup G n ≤ N := by
  intro g hg
  have hq := map_mem_dimensionSubgroup (QuotientGroup.mk' N) n hg
  rw [h, Subgroup.mem_bot] at hq
  exact (QuotientGroup.eq_one_iff g).mp hq

end
end GammaFour
