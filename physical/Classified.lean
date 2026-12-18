import Classification

theorem Review.classified : Review.classification := by
  constructor
  · intro P _ _ _ _ rank step r hr
    exact Review.power rank step hr
  intro Q _ _ _ r hr
  exact Review.tasks Q hr

#print axioms Review.classified
