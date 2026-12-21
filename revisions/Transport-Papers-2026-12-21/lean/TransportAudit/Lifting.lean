import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Lifting a coupling through a measurable perturbation of its first marginal.
    A regular conditional distribution of the second coordinate suffices. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory ProbabilityTheory

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

def Plans (σ : Measure E) (ν : Measure F) : Set (Measure (E × F)) :=
  {π | IsProbabilityMeasure π ∧ π.fst = σ ∧ π.snd = ν}

def change (T : E → E) (z : E × F) := (T z.1, z.2)

lemma measurable_change {T : E → E} (hT : Measurable T) :
    Measurable (change (F := F) T) :=
  (hT.comp measurable_fst).prodMk measurable_snd

theorem push {σ : Measure E} {ν : Measure F} {π : Measure (E × F)}
    {T : E → E} (hT : Measurable T) (hπ : π ∈ Plans σ ν) :
    π.map (change T) ∈ Plans (σ.map T) ν := by
  obtain ⟨hp,hf,hs⟩ := hπ
  refine ⟨⟨by rw [Measure.map_apply (measurable_change hT) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (measurable_change hT), ← hf, Measure.fst,
      Measure.map_map hT measurable_fst]
    rfl
  · rw [Measure.snd, Measure.map_map measurable_snd (measurable_change hT)]
    exact hs

theorem liftPlan [StandardBorelSpace F] [Nonempty F]
    {σ : Measure E} [IsProbabilityMeasure σ] {ν : Measure F} {β : Measure (E × F)}
    {T : E → E} (hT : Measurable T) (hβ : β ∈ Plans (σ.map T) ν) :
    ∃ π ∈ Plans σ ν, π.map (change T) = β := by
  obtain ⟨hp,hf,hs⟩ := hβ
  let κ := β.condKernel
  let π := σ ⊗ₘ (κ.comap T hT)
  have he : π.map (change T) = β := by
    calc π.map (change T)
      _ = (σ.map T) ⊗ₘ κ := by
        ext s hs'
        rw [Measure.map_apply (measurable_change hT) hs']
        unfold π
        rw [Measure.compProd_apply ((measurable_change hT) hs'), Measure.compProd_apply hs',
          lintegral_map (Kernel.measurable_kernel_prodMk_left hs') hT]
        rfl
      _ = β := by rw [← hf]; exact β.disintegrate β.condKernel
  refine ⟨π, ⟨inferInstance, Measure.fst_compProd _ _, ?_⟩, he⟩
  rw [← he, Measure.snd, Measure.map_map measurable_snd (measurable_change hT)] at hs
  exact hs

end TransportAudit.Reference
