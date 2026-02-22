
#define NUM_BUCKETS 64
#define KEY_SIZE 32

typedef struct Entry Entry;

struct Entry {
    uint8_t key[KEY_SIZE];
    uint32_t value;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable buckets[NUM_BUCKETS];
    uint32_t size;
} Table;

static uint32_t hash_key(const uint8_t key[_Nonnull KEY_SIZE])
{
    uint32_t hash = 2166136261U;

    for (uint32_t i = 0; i < KEY_SIZE; ++i) {
        hash ^= key[i];
        hash *= 16777619U;
    }

    return hash;
}

Table *_Nullable table_new(void)
{
    return (Table *)calloc(1, sizeof(Table));
}

static Entry *_Nullable table_find(const Table *_Nonnull table, const uint8_t key[_Nonnull KEY_SIZE])
{
    Entry *entry = table->buckets[hash_key(key) % NUM_BUCKETS];

    while (entry != nullptr) {
        if (memcmp(entry->key, key, KEY_SIZE) == 0) {
            return entry;
        }

        entry = entry->next;
    }

    return nullptr;
}

bool table_set(Table *_Nonnull table, const uint8_t key[_Nonnull KEY_SIZE], uint32_t value)
{
    Entry *found = table_find(table, key);

    if (found != nullptr) {
        found->value = value;
        return true;
    }

    Entry *entry = (Entry *)calloc(1, sizeof(Entry));

    if (entry == nullptr) {
        return false;
    }

    const uint32_t bucket = hash_key(key) % NUM_BUCKETS;
    memcpy(entry->key, key, KEY_SIZE);
    entry->value = value;
    entry->next = table->buckets[bucket];
    table->buckets[bucket] = entry;
    ++table->size;
    return true;
}

bool table_get(const Table *_Nonnull table, const uint8_t key[_Nonnull KEY_SIZE], uint32_t *_Nonnull value)
{
    const Entry *entry = table_find(table, key);

    if (entry == nullptr) {
        return false;
    }

    *value = entry->value;
    return true;
}

bool table_remove(Table *_Nonnull table, const uint8_t key[_Nonnull KEY_SIZE])
{
    const uint32_t bucket = hash_key(key) % NUM_BUCKETS;
    Entry *prev = nullptr;
    Entry *entry = table->buckets[bucket];

    while (entry != nullptr) {
        if (memcmp(entry->key, key, KEY_SIZE) == 0) {
            if (prev == nullptr) {
                table->buckets[bucket] = entry->next;
            } else {
                prev->next = entry->next;
            }

            free(entry);
            --table->size;
            return true;
        }

        prev = entry;
        entry = entry->next;
    }

    return false;
}

void table_kill(Table *_Nullable table)
{
    if (table == nullptr) {
        return;
    }

    for (uint32_t i = 0; i < NUM_BUCKETS; ++i) {
        Entry *entry = table->buckets[i];

        while (entry != nullptr) {
            Entry *next = entry->next;
            free(entry);
            entry = next;
        }
    }

    free(table);
}
