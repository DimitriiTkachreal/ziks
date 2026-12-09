/*
 * passguard.c - password protection system
 *
 * Password strength analysis, a complexity policy, a dictionary check,
 * salted iterated hashing for storage and login with account lockout.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define STORE		"passwd.dat"
#define MIN_LEN		8
#define MIN_CLASSES	3
#define ITER		100000
#define MAX_FAIL	3
#define SALT_LEN	16
#define HASH_LEN	32
#define GUESS_RATE	1e10	/* offline guesses per second, GPU estimate */

typedef unsigned int u32;
typedef unsigned long long u64;

/* --- SHA-256 --- */

struct sha256 {
	u32 h[8];
	u64 len;
	unsigned char buf[64];
	int n;
};

static u32 ror(u32 x, int c)
{
	return (x >> c) | (x << (32 - c));
}

static void sha256_block(struct sha256 *s, const unsigned char *p)
{
	static const u32 k[64] = {
		0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
		0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
		0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
		0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
		0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
		0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
		0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
		0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
		0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
		0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
		0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
		0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
		0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
		0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
		0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
		0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
	};
	u32 w[64], a, b, c, d, e, f, g, h, t1, t2;
	int i;

	for (i = 0; i < 16; i++)
		w[i] = (u32)p[i * 4] << 24 | (u32)p[i * 4 + 1] << 16 |
		       (u32)p[i * 4 + 2] << 8 | (u32)p[i * 4 + 3];
	for (i = 16; i < 64; i++) {
		u32 s0 = ror(w[i - 15], 7) ^ ror(w[i - 15], 18) ^ (w[i - 15] >> 3);
		u32 s1 = ror(w[i - 2], 17) ^ ror(w[i - 2], 19) ^ (w[i - 2] >> 10);
		w[i] = w[i - 16] + s0 + w[i - 7] + s1;
	}

	a = s->h[0]; b = s->h[1]; c = s->h[2]; d = s->h[3];
	e = s->h[4]; f = s->h[5]; g = s->h[6]; h = s->h[7];

	for (i = 0; i < 64; i++) {
		u32 s1 = ror(e, 6) ^ ror(e, 11) ^ ror(e, 25);
		u32 ch = (e & f) ^ (~e & g);
		u32 s0 = ror(a, 2) ^ ror(a, 13) ^ ror(a, 22);
		u32 mj = (a & b) ^ (a & c) ^ (b & c);

		t1 = h + s1 + ch + k[i] + w[i];
		t2 = s0 + mj;
		h = g; g = f; f = e; e = d + t1;
		d = c; c = b; b = a; a = t1 + t2;
	}

	s->h[0] += a; s->h[1] += b; s->h[2] += c; s->h[3] += d;
	s->h[4] += e; s->h[5] += f; s->h[6] += g; s->h[7] += h;
}

static void sha256_init(struct sha256 *s)
{
	s->h[0] = 0x6a09e667; s->h[1] = 0xbb67ae85;
	s->h[2] = 0x3c6ef372; s->h[3] = 0xa54ff53a;
	s->h[4] = 0x510e527f; s->h[5] = 0x9b05688c;
	s->h[6] = 0x1f83d9ab; s->h[7] = 0x5be0cd19;
	s->len = 0;
	s->n = 0;
}

static void sha256_update(struct sha256 *s, const void *data, int len)
{
	const unsigned char *p = data;

	s->len += len;
	while (len--) {
		s->buf[s->n++] = *p++;
		if (s->n == 64) {
			sha256_block(s, s->buf);
			s->n = 0;
		}
	}
}

static void sha256_final(struct sha256 *s, unsigned char *out)
{
	u64 bits = s->len * 8;
	int i;

	s->buf[s->n++] = 0x80;
	if (s->n > 56) {
		while (s->n < 64)
			s->buf[s->n++] = 0;
		sha256_block(s, s->buf);
		s->n = 0;
	}
	while (s->n < 56)
		s->buf[s->n++] = 0;
	for (i = 7; i >= 0; i--)
		s->buf[s->n++] = (unsigned char)(bits >> (i * 8));
	sha256_block(s, s->buf);

	for (i = 0; i < 8; i++) {
		out[i * 4] = (unsigned char)(s->h[i] >> 24);
		out[i * 4 + 1] = (unsigned char)(s->h[i] >> 16);
		out[i * 4 + 2] = (unsigned char)(s->h[i] >> 8);
		out[i * 4 + 3] = (unsigned char)s->h[i];
	}
}

static void sha256(const void *data, int len, unsigned char *out)
{
	struct sha256 s;

	sha256_init(&s);
	sha256_update(&s, data, len);
	sha256_final(&s, out);
}

/* --- password stretching: iterated salted SHA-256 --- */

static void derive(const char *pass, const unsigned char *salt,
		   int iter, unsigned char *out)
{
	unsigned char h[HASH_LEN];
	struct sha256 s;
	int i;

	sha256_init(&s);
	sha256_update(&s, salt, SALT_LEN);
	sha256_update(&s, pass, strlen(pass));
	sha256_final(&s, h);
	for (i = 1; i < iter; i++)
		sha256(h, HASH_LEN, h);
	memcpy(out, h, HASH_LEN);
}

static void tohex(const unsigned char *b, int n, char *s)
{
	static const char d[] = "0123456789abcdef";
	int i;

	for (i = 0; i < n; i++) {
		s[i * 2] = d[b[i] >> 4];
		s[i * 2 + 1] = d[b[i] & 0xf];
	}
	s[n * 2] = '\0';
}

static int fromhex(const char *s, unsigned char *b, int n)
{
	int i, hi, lo;

	for (i = 0; i < n; i++) {
		hi = s[i * 2];
		lo = s[i * 2 + 1];
		hi = hi <= '9' ? hi - '0' : (hi | 0x20) - 'a' + 10;
		lo = lo <= '9' ? lo - '0' : (lo | 0x20) - 'a' + 10;
		if (hi < 0 || hi > 15 || lo < 0 || lo > 15)
			return -1;
		b[i] = (unsigned char)(hi << 4 | lo);
	}
	return 0;
}

/* --- input --- */

static int echo_input;	/* with -e, echo lines read from a redirected file */

static void read_line(char *s, int size)
{
	if (!fgets(s, size, stdin))
		s[0] = '\0';
	s[strcspn(s, "\r\n")] = '\0';
	if (echo_input)
		printf("%s\n", s);
}

/* --- strength analysis --- */

static void analyze(const char *pass, int *classes, double *bits, double *secs)
{
	int lower = 0, upper = 0, digit = 0, special = 0;
	int len = strlen(pass), i, r;

	for (i = 0; i < len; i++) {
		unsigned char c = pass[i];
		if (c >= 'a' && c <= 'z')
			lower = 1;
		else if (c >= 'A' && c <= 'Z')
			upper = 1;
		else if (c >= '0' && c <= '9')
			digit = 1;
		else
			special = 1;
	}
	*classes = lower + upper + digit + special;

	r = lower * 26 + upper * 26 + digit * 10 + special * 33;
	if (r < 1)
		r = 1;
	*bits = len * log2((double)r);
	*secs = pow(2.0, *bits) / 2.0 / GUESS_RATE;
}

static void print_time(double secs)
{
	if (secs < 1)
		printf("< 1 second");
	else if (secs < 3600)
		printf("%.0f seconds", secs);
	else if (secs < 86400)
		printf("%.1f hours", secs / 3600);
	else if (secs < 31557600.0)
		printf("%.1f days", secs / 86400);
	else
		printf("%.3g years", secs / 31557600.0);
}

/* top common passwords, rejected by policy */
static const char *blacklist[] = {
	"123456", "123456789", "12345678", "qwerty", "password",
	"111111", "12345", "123123", "1234567", "qwerty123",
	"1q2w3e", "000000", "iloveyou", "admin", "root",
	"qwertyuiop", "dragon", "monkey", "letmein", "welcome",
	NULL
};

static int in_blacklist(const char *pass)
{
	int i;

	for (i = 0; blacklist[i]; i++)
		if (!strcmp(pass, blacklist[i]))
			return 1;
	return 0;
}

static int check_policy(const char *pass)
{
	int classes, ok = 1;
	double bits, secs;

	analyze(pass, &classes, &bits, &secs);

	if ((int)strlen(pass) < MIN_LEN) {
		printf("- length %d, at least %d required\n",
		       (int)strlen(pass), MIN_LEN);
		ok = 0;
	}
	if (classes < MIN_CLASSES) {
		printf("- %d character classes, at least %d required\n",
		       classes, MIN_CLASSES);
		ok = 0;
	}
	if (in_blacklist(pass)) {
		printf("- password is in the list of common passwords\n");
		ok = 0;
	}
	return ok;
}

static void cmd_analyze(void)
{
	char pass[128];
	int classes;
	double bits, secs;

	printf("Password: ");
	read_line(pass, sizeof(pass));
	analyze(pass, &classes, &bits, &secs);

	printf("Length: %d\n", (int)strlen(pass));
	printf("Character classes: %d of 4\n", classes);
	printf("Entropy: %.1f bits\n", bits);
	printf("Brute-force time at %g guesses/s: ", GUESS_RATE);
	print_time(secs);
	printf("\nVerdict: %s\n",
	       bits < 40 ? "weak" : bits < 60 ? "medium" : "strong");
}

/* --- storage --- */

static void gen_salt(unsigned char *salt)
{
	FILE *f = fopen("/dev/urandom", "rb");
	int i;

	if (f) {
		if (fread(salt, 1, SALT_LEN, f) != SALT_LEN)
			for (i = 0; i < SALT_LEN; i++)
				salt[i] = (unsigned char)rand();
		fclose(f);
	} else {
		for (i = 0; i < SALT_LEN; i++)
			salt[i] = (unsigned char)rand();
	}
}

/* record: user:salthex:iter:hashhex:fails */
static int find_user(const char *user, char *line, int size)
{
	FILE *f = fopen(STORE, "r");
	char buf[512], *p;

	if (!f)
		return 0;
	while (fgets(buf, sizeof(buf), f)) {
		p = strchr(buf, ':');
		if (!p)
			continue;
		if ((int)strlen(user) == p - buf &&
		    !strncmp(buf, user, p - buf)) {
			buf[strcspn(buf, "\r\n")] = '\0';
			strncpy(line, buf, size - 1);
			line[size - 1] = '\0';
			fclose(f);
			return 1;
		}
	}
	fclose(f);
	return 0;
}

static void set_fails(const char *user, int fails)
{
	FILE *f = fopen(STORE, "r");
	FILE *t;
	char buf[512], *p;

	if (!f)
		return;
	t = fopen(STORE ".tmp", "w");
	if (!t) {
		fclose(f);
		return;
	}
	while (fgets(buf, sizeof(buf), f)) {
		p = strchr(buf, ':');
		if (p && (int)strlen(user) == p - buf &&
		    !strncmp(buf, user, p - buf)) {
			char *q = strrchr(buf, ':');
			if (q) {
				*q = '\0';
				fprintf(t, "%s:%d\n", buf, fails);
				continue;
			}
		}
		fputs(buf, t);
	}
	fclose(f);
	fclose(t);
	remove(STORE);
	rename(STORE ".tmp", STORE);
}

static void cmd_register(void)
{
	char user[64], pass[128], line[512];
	unsigned char salt[SALT_LEN], hash[HASH_LEN];
	char salthex[SALT_LEN * 2 + 1], hashhex[HASH_LEN * 2 + 1];
	FILE *f;

	printf("New user: ");
	read_line(user, sizeof(user));
	if (strchr(user, ':') || !user[0]) {
		printf("Invalid user name\n");
		return;
	}
	if (find_user(user, line, sizeof(line))) {
		printf("User already exists\n");
		return;
	}

	printf("Password: ");
	read_line(pass, sizeof(pass));
	if (!check_policy(pass)) {
		printf("Password rejected by policy\n");
		return;
	}

	gen_salt(salt);
	derive(pass, salt, ITER, hash);
	tohex(salt, SALT_LEN, salthex);
	tohex(hash, HASH_LEN, hashhex);

	f = fopen(STORE, "a");
	if (!f) {
		printf("Cannot open %s\n", STORE);
		return;
	}
	fprintf(f, "%s:%s:%d:%s:0\n", user, salthex, ITER, hashhex);
	fclose(f);
	printf("User %s registered, password stored as a salted iterated hash\n",
	       user);
}

static void cmd_login(void)
{
	char user[64], pass[128], line[512];
	char *f1, *f2, *f3, *f4, *f5;
	unsigned char salt[SALT_LEN], hash[HASH_LEN], want[HASH_LEN];
	int iter, fails;

	printf("User: ");
	read_line(user, sizeof(user));
	if (!find_user(user, line, sizeof(line))) {
		printf("Access denied\n");
		return;
	}

	f1 = strtok(line, ":");
	f2 = strtok(NULL, ":");
	f3 = strtok(NULL, ":");
	f4 = strtok(NULL, ":");
	f5 = strtok(NULL, ":");
	if (!f1 || !f2 || !f3 || !f4 || !f5) {
		printf("Corrupt record\n");
		return;
	}
	iter = atoi(f3);
	fails = atoi(f5);

	if (fails >= MAX_FAIL) {
		printf("Account %s is locked after %d failed attempts\n",
		       user, MAX_FAIL);
		return;
	}
	if (fromhex(f2, salt, SALT_LEN) || fromhex(f4, want, HASH_LEN)) {
		printf("Corrupt record\n");
		return;
	}

	printf("Password: ");
	read_line(pass, sizeof(pass));
	derive(pass, salt, iter, hash);

	if (!memcmp(hash, want, HASH_LEN)) {
		set_fails(user, 0);
		printf("Access granted\n");
	} else {
		fails++;
		set_fails(user, fails);
		if (fails >= MAX_FAIL)
			printf("Access denied, account locked after %d attempts\n",
			       MAX_FAIL);
		else
			printf("Access denied, attempt %d of %d\n",
			       fails, MAX_FAIL);
	}
}

int main(int argc, char **argv)
{
	char s[16];

	if (argc > 1 && !strcmp(argv[1], "-e"))
		echo_input = 1;

	for (;;) {
		printf("\nPassGuard  [1] analyze  [2] register  [3] login  [0] exit\n> ");
		read_line(s, sizeof(s));
		if (s[0] == '1')
			cmd_analyze();
		else if (s[0] == '2')
			cmd_register();
		else if (s[0] == '3')
			cmd_login();
		else if (s[0] == '0' || feof(stdin))
			break;
	}
	return 0;
}
