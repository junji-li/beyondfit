# M03 v1. Frozen G1 input and ridge fit helpers, preserved verbatim.
# BF-G1-RQ2-01. Base R prototype for the frozen rank-one contrast experiment.
# The panel has two donor rows, one treated row, two pre columns, and one post column.

rq2_panel_contrasts <- function(panel) {
  if (!is.matrix(panel) || !identical(dim(panel), c(3L, 3L)) ||
      !is.numeric(panel) || !all(is.finite(panel))) {
    stop("Expected a finite numeric 3 x 3 panel: treated row and post column last.")
  }
  donor_pre <- panel[1:2, 1:2]
  treated_pre <- panel[3, 1:2]
  donor_post <- panel[1:2, 3]
  contrast <- c(1, -1) / 2
  D <- sum(contrast * (donor_pre %*% contrast))
  X <- sum(contrast * (treated_pre - colMeans(donor_pre)))
  Q <- sum(contrast * (donor_post - rowMeans(donor_pre)))
  H <- unname(panel[3, 3]) - mean(treated_pre) - mean(donor_post) + mean(donor_pre)
  c(D = D, X = X, Q = Q, H = H)
}

rq2_fit <- function(panel, gamma_u, gamma_t) {
  rq2_fit_contrasts(rq2_panel_contrasts(panel), gamma_u, gamma_t)
}

rq2_fit_contrasts <- function(contrasts, gamma_u, gamma_t) {
  D <- unname(contrasts["D"])
  X <- unname(contrasts["X"])
  Q <- unname(contrasts["Q"])
  H <- unname(contrasts["H"])
  ridge_contrast <- function(target, penalty) {
    ridge_scale <- sqrt(penalty) / sqrt(2)
    scale <- max(abs(D), ridge_scale)
    scaled_D <- D / scale
    coefficient <- scaled_D / (scaled_D^2 + (ridge_scale / scale)^2)
    max(-1, min(1, coefficient * target / scale))
  }
  a <- ridge_contrast(X, gamma_u)
  l <- ridge_contrast(Q, gamma_t)
  unit <- c(1 + a, 1 - a) / 2
  time <- c(1 + l, 1 - l) / 2
  g <- a * Q + X * l - D * a * l
  list(observed = c(D = D, X = X, Q = Q, H = H), t = H - g, g = g,
       a = a, l = l, unit = unit, time = time,
       rmse = c(unit = abs(X - D * a), time = abs(Q - D * l)),
       ess = c(unit = 1 / sum(unit^2), time = 1 / sum(time^2)))
}

rq2_read_contrasts <- function(path) {
  input <- read.csv(path, header = FALSE, row.names = NULL)
  required <- c("D", "X", "Q", "H")
  if (nrow(input) == 2L && identical(unname(unlist(input[1, ])), required)) {
    return(setNames(as.numeric(unlist(input[2, ])), required))
  }
  rq2_panel_contrasts(as.matrix(input))
}

# Python's Fraction receives the exact IEEE binary inputs via hexadecimal.
# No fit, diagnostic, or truth field of another record is shared across jobs.
.m03_script <- local({
  files <- unlist(lapply(sys.frames(), function(frame) frame$ofile))
  files <- c(rev(files), sub("^--file=", "", grep("^--file=", commandArgs(), value=TRUE)))
  paths <- c(file.path(dirname(files), "certify.py"), "M03_v1/certify.py","certify.py")
  opts <- Sys.getenv("M03_HOME")
  if (nzchar(opts)) paths <- c(file.path(opts,"certify.py"),paths)
  normalizePath(paths[which(file.exists(paths))[1L]], mustWork=TRUE)
})

.m03_job <- function(input,training_sd,gamma_u,gamma_t,Gamma,thresholds=0,alpha=.05,
                     noise_basis="known_gaussian", panel=FALSE) {
  req <- c("D","X","Q","H")
  if (panel) {
    obs <- rq2_panel_contrasts(input)
    raw <- as.vector(t(input))
  } else {
    stopifnot(is.numeric(input),is.null(dim(input)),length(input)==4L,
              setequal(names(input),req),all(is.finite(input)))
    obs <- raw <- input[req]
  }
  scalar <- function(x) is.numeric(x) && length(x)==1L && is.finite(x)
  stopifnot(scalar(training_sd),training_sd>=0,scalar(gamma_u),gamma_u>0,
            scalar(gamma_t),gamma_t>0,is.numeric(Gamma),length(Gamma)==1L,!is.na(Gamma),Gamma>=0,
            is.numeric(thresholds),length(thresholds)>0L,all(is.finite(thresholds)),
            scalar(alpha),alpha>0,alpha<1)
  basis <- match.arg(noise_basis,c("known_gaussian","scenario"))
  fit <- rq2_fit_contrasts(obs,gamma_u,gamma_t)
  if (!all(is.finite(unlist(fit)))) stop("Non-finite observed fit. No certification.")
  pars <- c(fit$a,fit$l,gamma_u,gamma_t,training_sd,Gamma,alpha)
  reqs <- vapply(thresholds,function(k) paste(sprintf("%a",as.double(c(pars,k,raw))),collapse=" "),
                 character(1),USE.NAMES=FALSE)
  fit$delta0 <- c(lower=-Gamma,upper=Gamma)
  fit$specification <- list(training_sd=training_sd,alpha=alpha,noise_basis=basis,
    training_family="rank_one_D_X_Q",Gamma=Gamma,gamma_u=gamma_u,gamma_t=gamma_t,
    weight_rule="fixed_positive_ridge_with_intercepts")
  fit$box_target <- if (basis=="scenario") "conditional_sensitivity" else
    if (training_sd==0) "exact_signal" else "marginal_confidence_set"
  list(fit=fit,requests=reqs,k=thresholds)
}

.m03_bridge <- function(lines) {
  input <- tempfile(); output <- tempfile()
  on.exit(unlink(c(input,output)))
  writeLines(lines,input,useBytes=TRUE)
  status <- system2(Sys.getenv("M03_PYTHON","python3"),
                    c("-I","-B",shQuote(.m03_script),shQuote(input),shQuote(output)))
  if (status!=0L) stop("M03 backend did not finish. No decisions issued.")
  df <- utils::read.delim(output,colClasses="character",na.strings="NA",
                          check.names=FALSE,quote="",comment.char="")
  stopifnot(identical(df$id,as.character(seq_along(lines))))
  for (j in 2:(match("kind",names(df))-1L)) {
    v <- as.numeric(df[[j]])
    stopifnot(identical(is.na(v),is.na(df[[j]])))
    df[[j]] <- v
  }
  as.list(df)
}

.m03_unpack <- function(job,Z,indices) {
  j <- indices[1L]
  fit <- job$fit
  fit$t_frozen <- fit$t
  if (!is.na(Z$t[j])) fit$t <- Z$t[j]
  fit$box_radius <- Z$radius[j]
  fit$box <- rbind(lower=c(m=Z$ml[j],x=Z$xl[j],q=Z$ql[j]),
                   upper=c(m=Z$mu[j],x=Z$xu[j],q=Z$qu[j]))
  fit$B_visible <- c(Z$vl[j],Z$vu[j])
  fit$B <- c(Z$bl[j],Z$bu[j])
  fit$corrected <- c(Z$cl[j],Z$cu[j])
  fit$set_kind <- Z$kind[j]
  fit$certificate <- list(version="M03-v1",guard=Z$guard[j],
    t_bounds=c(Z$t_low[j],Z$t_high[j]),radius_bounds=c(Z$radius_low[j],Z$radius[j]),
    ridge_difference=c(a=Z$a_error[j],l=Z$l_error[j]))
  if (fit$set_kind %in% c("exact_box_image","closed_outer_bound")) {
    fit$alignment <- list(rho_witnessed=c(-1,1)[c(Z$neg[j],Z$pos[j])==1],
                          zero_norm=Z$zero[j])
    D <- fit$observed[["D"]]; X <- fit$observed[["X"]]; Q <- fit$observed[["Q"]]
    plugin <- (X-D*fit$a)/D*(Q-D*fit$l)
    fit$plugin <- c(visible=plugin,H_W=abs(plugin),rho_W=if(plugin==0) NA_real_ else sign(plugin),
                    low_rank_difference=X/D*Q-fit$g)
  }
  fit$decisions <- lapply(seq_along(indices),function(i) {
    row <- indices[i]
    witness <- NULL
    if (!is.na(Z$w_exact[row])) {
      # Numeric witness is for display. Fraction strings retain the certificate.
      witness <- data.frame(m=Z$w_m[row],x=Z$w_x[row],q=Z$w_q[row],
        B_visible=Z$w_B_visible[row],delta0=Z$w_delta0[row],B=Z$w_B[row],
        corrected=Z$w_corrected[row],h=Z$w_h[row])
    }
    list(threshold=job$k[i],original_side=Z$orig[row],exact_hit=Z$hit[row],
      possible_strict_reversal=Z$possible[row],necessary_strict_reversal=Z$necessary[row],
      certified_side=Z$side[row],decision=Z$decision[row],reason=Z$reason[row],
      gamma_breakdown=Z$breakdown[row],witness=witness,witness_exact=Z$w_exact[row],
      gamma_breakdown_bounds=c(Z$breakdown[row],Z$breakdown_hi[row]),
      contact_exact=Z$contact[row],
      margin=c(Z$margin_lo[row],Z$margin_hi[row]),guard=Z$guard[row])
  })
  fit$unsigned <- list(B=c(Z$rl[j],Z$ru[j]),corrected=c(Z$ul[j],Z$uu[j]),
                        side=Z$unsigned[indices])
  fit
}

.m03_run <- function(jobs) {
  requests <- lapply(jobs, function(job) job$requests)
  Z <- .m03_bridge(unlist(requests,use.names=FALSE))
  ends <- c(0L,cumsum(lengths(requests)))
  lapply(seq_along(jobs),function(i)
    .m03_unpack(jobs[[i]],Z,seq.int(ends[i]+1L,ends[i+1L])))
}

rq2_rank_one <- function(panel, training_sd, gamma_u, gamma_t, Gamma,
                         thresholds = 0, alpha = 0.05,
                         noise_basis = c("known_gaussian", "scenario")) {
  .m03_run(list(.m03_job(panel,training_sd,gamma_u,gamma_t,Gamma,thresholds,alpha,
                         match.arg(noise_basis),panel=TRUE)))[[1L]]
}
rq2_rank_one_contrasts <- function(contrasts, training_sd, gamma_u, gamma_t, Gamma,
                                   thresholds = 0, alpha = 0.05,
                                   noise_basis = c("known_gaussian", "scenario")) {
  .m03_run(list(.m03_job(contrasts,training_sd,gamma_u,gamma_t,Gamma,thresholds,alpha,
                         match.arg(noise_basis))))[[1L]]
}

# Batch jobs have the same named arguments as the single-panel API.
rq2_rank_one_batch <- function(jobs) {
  stopifnot(is.list(jobs),length(jobs)>0)
  .m03_run(lapply(jobs,function(arg) {
    stopifnot(is.list(arg),!anyDuplicated(names(arg)),xor("panel"%in%names(arg),"contrasts"%in%names(arg)),
              all(names(arg)%in%c("panel","contrasts","training_sd","gamma_u","gamma_t",
                                    "Gamma","thresholds","alpha","noise_basis")))
    ispanel <- "panel"%in%names(arg)
    names(arg)[names(arg)%in%c("panel","contrasts")] <- "input"
    arg$panel <- ispanel
    do.call(.m03_job,arg)
  }))
}

if (sys.nframe()==0L) {
  args <- commandArgs(trailingOnly=TRUE)
  if (length(args)<5L || length(args)>9L) stop("Expected CSV sd gamma_u gamma_t Gamma [k_csv] [alpha] [basis] [new.rds]")
  x <- utils::read.csv(args[1],header=FALSE,row.names=NULL)
  ispanel <- nrow(x)==3L && ncol(x)==3L
  job <- list(training_sd=as.numeric(args[2]),gamma_u=as.numeric(args[3]),
              gamma_t=as.numeric(args[4]),Gamma=as.numeric(args[5]))
  if(ispanel) job$panel <- as.matrix(x) else job$contrasts <- rq2_read_contrasts(args[1])
  if(length(args)>=6) job$thresholds <- as.numeric(strsplit(args[6],",",fixed=TRUE)[[1]])
  if(length(args)>=7) job$alpha <- as.numeric(args[7])
  if(length(args)>=8) job$noise_basis <- args[8]
  result <- rq2_rank_one_batch(list(job))[[1L]]
  if(length(args)==9L) {
    if(file.exists(args[9])) stop("Output exists")
    saveRDS(result,args[9])
  }
  print(result)
}
