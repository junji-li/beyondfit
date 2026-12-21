# Two donors and one treated unit. Treatment begins in the last column.
source("rq2_rank_one.R")
panel <- rbind(c(4, -4, 2), c(-4, 4, -2), c(2, -2, 1.125))
check_threshold <- function(radius) {
  fit <- rq2_rank_one_batch(list(list(
    panel = panel, training_sd = 0, gamma_u = 2, gamma_t = 2,
    Gamma = radius, thresholds = 0
  )))[[1]]
  fit$decisions[[1]]$decision
}
radii <- c(0, 0.125, 0.25)
result <- vapply(radii, check_threshold, character(1))
print(data.frame(Gamma = radii, decision = result))
stopifnot(identical(unname(result), c("retain", "abstain", "abstain")))
