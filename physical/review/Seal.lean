import Link

theorem Review.certified : Review.results :=
  ⟨Review.provision, Review.recurrence, Review.charge, Review.convergence,
    Tickets.Deck.Space.binomial_peak, Tickets.Deck.Space.binomial_average⟩

#print axioms Review.certified
